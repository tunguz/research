"""Core numerical engine for track E1 (E57 six-basis orbit [10,11,12,14,16,19]).

Model (G fixed, default G = I): a Bob setting can exclude the word set T iff
G lies in C(T) = cone{v v^dag : v a special line hit by every word of T}
               + sum{PSD(a^perp) : a an Alice ray in every word of T}.
Special lines are the common perpendiculars of any two distinct Alice rays
(povm_check.Cone / evaluator.Config.special_lines, which includes the Alice
rays themselves as perpendiculars of two rays of one basis).

This module provides
  * the generator data (108 lines + 18 planes, masks as Python ints),
  * a direct Clarabel SOCP oracle for  G in cone(E)  returning either a
    feasible decomposition or a VERIFIED dual certificate H (Tr HG < 0,
    v^dag H v >= 0 on lines of E, H|a^perp PSD on planes of E),
  * certificate caching (an infeasible E is certified by any cached H whose
    nonnegativity set OK(H) contains E) and symmetry (36 word permutations),
  * best-first pricing over closed generator sets with certificate branching.

All of this is numerical (floating point); certificates are robustified
(shifted by a multiple of G^{-1}... for G = I simply by tau/4 * I) so that they
can later be rationalised and checked exactly by the standalone verifier.
"""
import heapq
import itertools
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'search'))
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'families'))

import library_sweep as LS          # noqa: E402
from evaluator import Config, same_ray   # noqa: E402
import povm_check as PC             # noqa: E402

IDX = [10, 11, 12, 14, 16, 19]


def popcount(x):
    return x.bit_count()


def bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out


def hvec(M):
    """Hermitian 3x3 -> R^9: diag, Re upper, Im upper."""
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 2].real, M[1, 2].real,
                     M[0, 1].imag, M[0, 2].imag, M[1, 2].imag])


def hmat(z):
    """Inverse pairing: z (dual of hvec rows) -> Hermitian H with z.hvec(M) = Tr(H M)."""
    H = np.zeros((3, 3), dtype=complex)
    H[0, 0], H[1, 1], H[2, 2] = z[0], z[1], z[2]
    for (i, j), kr, ki in (((0, 1), 3, 6), ((0, 2), 4, 7), ((1, 2), 5, 8)):
        H[i, j] = (z[kr] + 1j * z[ki]) / 2
        H[j, i] = np.conj(H[i, j])
    return H


class Engine:
    def __init__(self, idx=IDX, G=None, sym=True):
        LS.init('e57')
        self.idx = list(idx)
        alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
        self.C = Config(alice)
        self.cone = PC.Cone(self.C, None)
        C, cone = self.C, self.cone
        self.nb = len(C.words)
        self.ALLW = (1 << self.nb) - 1
        self.nl = cone.nl
        self.lines = [np.asarray(v) for v in cone.lines]
        self.planes = [np.asarray(U) for U in cone.planes]
        self.masks = list(cone.masks)
        self.ng = len(self.masks)
        self.ALLG = (1 << self.ng) - 1
        self.elig = [0] * self.nb
        for g, m in enumerate(self.masks):
            for w in bits(m):
                self.elig[w] |= 1 << g
        self.G = np.eye(3, dtype=complex) if G is None else np.asarray(G, dtype=complex)
        self.Ginv = np.linalg.inv(self.G)
        # columns of the equality constraint for each generator
        self.cols = []
        for g in range(self.ng):
            if g < self.nl:
                v = self.lines[g]
                self.cols.append(hvec(np.outer(v, v.conj()))[:, None])
            else:
                U = self.planes[g - self.nl]
                u1, u2 = U[:, 0], U[:, 1]
                c = [hvec(np.outer(u1, u1.conj())), hvec(np.outer(u2, u2.conj())),
                     hvec(np.outer(u1, u2.conj()) + np.outer(u2, u1.conj())),
                     hvec(1j * np.outer(u1, u2.conj()) - 1j * np.outer(u2, u1.conj()))]
                self.cols.append(np.array(c).T)
        self.bvec = hvec(self.G)
        # spanning vectors for rank test
        self.span = [self.lines[g][None, :] if g < self.nl else self.planes[g - self.nl].T for g in range(self.ng)]
        # symmetries
        self.wperms = []
        self.gperms = []
        if sym:
            import cg_sym
            self.wperms = cg_sym.symmetry_word_perms(C, None if G is None else self.G)
            mi = {m: i for i, m in enumerate(self.masks)}
            for wp in self.wperms:
                gp = [mi[self.apply_wperm(m, wp)] for m in self.masks]
                self.gperms.append(gp)
            self._build_tables()
            self._build_np()
        # word orbits
        self.worb = [-1] * self.nb
        self.orbits = []
        for w in range(self.nb):
            if self.worb[w] >= 0:
                continue
            o = sorted(set([p[w] for p in self.wperms] + [w]))
            for u in o:
                self.worb[u] = len(self.orbits)
            self.orbits.append(o)
        self.orbmask = [sum(1 << w for w in o) for o in self.orbits]
        # caches
        self.fcache = {}           # E -> True/False
        self.certs = []            # list of (OKmask, H) (H robustified, numpy)
        self.cert_ok = []          # OK masks only (for speed)
        self.feas_sets = []        # feasible generator sets (supports)
        self.nsdp = 0
        self.tsdp = 0.0

    # ---------------- symmetry helpers ----------------
    @staticmethod
    def apply_wperm(mask, wp):
        out = 0
        x = mask
        while x:
            low = x & -x
            out |= 1 << wp[low.bit_length() - 1]
            x ^= low
        return out

    def _build_np(self):
        P = np.array(self.gperms, dtype=np.int64)            # P[k][g] = image of g
        INV = np.argsort(P, axis=1)                            # INV[k][j] = g with P[k][g] = j
        self.INV = INV
        self.nbytes_g = (self.ng + 7) // 8

    def canon_many(self, Es):
        """Canonical keys (tuple of two uint64, min over the symmetric images) for a list of E."""
        if not self.gperms:
            return [E for E in Es]
        nbt = 16
        buf = b''.join(E.to_bytes(nbt, 'little') for E in Es)
        B = np.unpackbits(np.frombuffer(buf, dtype=np.uint8).reshape(len(Es), nbt), axis=1, bitorder='little')[:, :self.ng]
        I = B[:, self.INV]                                      # (c, K, ng)
        pad = np.zeros(I.shape[:2] + (128 - self.ng,), dtype=np.uint8)
        I = np.concatenate([I, pad], axis=2)
        pk = np.packbits(I, axis=2, bitorder='little')          # (c, K, 16)
        u = pk.view('<u8')                                       # (c, K, 2): low, high
        hi = u[:, :, 1]
        lo = u[:, :, 0]
        # lexicographic min over K of (hi, lo)
        hmin = hi.min(axis=1)
        lo2 = np.where(hi == hmin[:, None], lo, np.iinfo(np.uint64).max)
        lmin = lo2.min(axis=1)
        return list(zip(hmin.tolist(), lmin.tolist()))

    def _build_tables(self):
        self.nchunk = (self.ng + 7) // 8
        self.tables = []
        for gp in self.gperms:
            tp = []
            for j in range(self.nchunk):
                tab = [0] * 256
                for byte in range(256):
                    out = 0
                    for b in range(8):
                        if (byte >> b) & 1:
                            g = 8 * j + b
                            if g < self.ng:
                                out |= 1 << gp[g]
                    tab[byte] = out
                tp.append(tab)
            self.tables.append(tp)

    def gimage(self, E, k):
        tp = self.tables[k]
        out = 0
        j = 0
        while E:
            out |= tp[j][E & 255]
            E >>= 8
            j += 1
        return out

    def canon(self, E):
        if not self.gperms:
            return E
        return min(self.gimage(E, k) for k in range(len(self.gperms)))

    # ---------------- sets ----------------
    def T_of(self, E):
        T = self.ALLW
        for g in bits(E):
            T &= self.masks[g]
        return T

    def E_of(self, T):
        E = 0
        notT = ~T
        for g, m in enumerate(self.masks):
            if (T & ~m) == 0:
                E |= 1 << g
        return E

    def rank(self, E):
        gs = bits(E)
        if not gs:
            return 0
        M = np.vstack([self.span[g] for g in gs])
        return np.linalg.matrix_rank(M, tol=1e-8)

    # ---------------- oracle ----------------
    def sdp(self, E):
        """Clarabel SOCP: G in cone(E)?  Returns (True, x) or (False, H) or (None, None)."""
        import clarabel
        gs = bits(E)
        lines = [g for g in gs if g < self.nl]
        planes = [g for g in gs if g >= self.nl]
        nL, nP = len(lines), len(planes)
        n = nL + 4 * nP
        Aeq = np.hstack([self.cols[g] for g in lines + planes]) if gs else np.zeros((9, 0))
        rows = [sp.csc_matrix(Aeq)]
        if nL:
            rows.append(sp.hstack([-sp.identity(nL, format='csc'), sp.csc_matrix((nL, 4 * nP))]))
        Lb = np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]], dtype=float)
        if nP:
            blk = sp.block_diag([sp.csc_matrix(-Lb)] * nP, format='csc')
            rows.append(sp.hstack([sp.csc_matrix((4 * nP, nL)), blk]))
        A = sp.vstack(rows, format='csc')
        b = np.concatenate([self.bvec, np.zeros(nL + 4 * nP)])
        cones = [clarabel.ZeroConeT(9)]
        if nL:
            cones.append(clarabel.NonnegativeConeT(nL))
        for _ in range(nP):
            cones.append(clarabel.SecondOrderConeT(4))
        P = sp.csc_matrix((n, n))
        q = np.zeros(n)
        st = clarabel.DefaultSettings()
        st.verbose = False
        t0 = time.time()
        solver = clarabel.DefaultSolver(P, q, A, b, cones, st)
        sol = solver.solve()
        self.tsdp += time.time() - t0
        self.nsdp += 1
        status = str(sol.status)
        if status == 'Solved' or status == 'AlmostSolved':
            return True, np.array(sol.x)
        if 'PrimalInfeasible' in status:
            z = np.array(sol.z)
            H = hmat(z[:9])
            return False, H
        return None, None

    def robustify(self, H, E):
        """Normalise H, check it certifies E, shift by tau/4 * Ginv-direction.
        For general G we need Tr(H G) < 0; shift by s*Ginv/3 changes Tr(HG) by s.
        Returns (OKmask, H') or None."""
        H = (H + H.conj().T) / 2
        nrm = np.max(np.abs(np.linalg.eigvalsh(H)))
        if nrm <= 0:
            return None
        H = H / nrm
        tau = -np.trace(H @ self.G).real
        if tau < 1e-6:
            return None
        # shift: H' = H + (tau/4) * I   (for G = I; general G: + (tau/4) * I / Tr G...)
        # Tr(H' G) = -tau + (tau/4) Tr(G); choose shift s with s*Tr(G) = 3tau/4
        s = 0.75 * tau / np.trace(self.G).real
        Hs = H + s * np.eye(3)
        ok = self.ok_mask(Hs)
        if (E & ~ok) != 0:
            return None
        return ok, Hs

    def ok_mask(self, H, delta=1e-7):
        ok = 0
        for g in range(self.ng):
            if g < self.nl:
                v = self.lines[g]
                if np.vdot(v, H @ v).real >= delta:
                    ok |= 1 << g
            else:
                U = self.planes[g - self.nl]
                K = U.conj().T @ H @ U
                if np.linalg.eigvalsh((K + K.conj().T) / 2)[0] >= delta:
                    ok |= 1 << g
        return ok

    def add_cert(self, ok, H):
        import bisect
        if not hasattr(self, '_certkeys'):
            self._certkeys = []
        imgs = {ok}
        for k in range(len(self.gperms)):
            imgs.add(self.gimage(ok, k))
        self.certs.append((ok, H))
        for okk in imgs:
            key = -okk.bit_count()
            pos = bisect.bisect_right(self._certkeys, key)
            self._certkeys.insert(pos, key)
            self.cert_ok.insert(pos, okk)

    def find_cert(self, E):
        for i, ok in enumerate(self.cert_ok):
            if (E & ~ok) == 0:
                return i
        return None

    def feasible(self, E):
        """Returns (status, info): status True (feasible), False (certified
        infeasible; info = OK mask of a certificate), None (undecided: treated
        as feasible by callers, which is conservative)."""
        r = self.fcache.get(E)
        if r is not None:
            return r
        gs = bits(E)
        if not gs:
            res = (False, 0)          # H = -I certifies the empty set; OK(H) = {}
            self.fcache[E] = res
            return res
        M = np.vstack([self.span[g] for g in gs])
        _, s, vh = np.linalg.svd(M.conj())
        rk = int((s > 1e-8).sum())
        if rk < 3:
            x = vh[-1].conj()          # conj(v).x = 0 for every generator vector v
            ok = self.ok_mask_rank(x)
            if (E & ~ok) == 0:
                res = (False, ok)
                self.fcache[E] = res
                self.nrank = getattr(self, 'nrank', 0) + 1
                return res
        ci = self.find_cert(E)
        if ci is not None:
            res = (False, self.cert_ok[ci])
            self.fcache[E] = res
            return res
        for F in self.feas_sets:
            if (F & ~E) == 0:
                self.fcache[E] = (True, F)
                return (True, F)
        st, info = self.sdp(E)
        if st is True:
            self.feas_sets.append(E)
            res = (True, E)
        elif st is False:
            rb = self.robustify(info, E)
            if rb is None:
                res = (None, None)
            else:
                ok, Hs = rb
                self.add_cert(ok, Hs)
                res = (False, ok)
        else:
            res = (None, None)
        self.fcache[E] = res
        return res

    def ok_mask_rank(self, x):
        """Generators orthogonal to x (lines with v ⟂ x, planes containing x... no:
        plane a^perp is orthogonal to x iff x || a).  For H = -x x^dag:
        v^dag H v = -|<x,v>|^2 >= 0 iff v ⟂ x; H|plane PSD iff plane ⟂ x."""
        ok = 0
        for g in range(self.ng):
            if g < self.nl:
                if abs(np.vdot(x, self.lines[g])) < 1e-9:
                    ok |= 1 << g
            else:
                U = self.planes[g - self.nl]
                if np.linalg.norm(x.conj() @ U) < 1e-9:
                    ok |= 1 << g
        return ok

    # ---------------- weights ----------------
    def make_weight(self, mu):
        """mu: array over words.  Returns a fast evaluator T -> mu(T)."""
        mu = np.asarray(mu, dtype=float)
        vals = {}
        for w in range(self.nb):
            if mu[w] > 0:
                key = round(float(mu[w]), 12)
                vals.setdefault(key, 0)
                vals[key] |= 1 << w
        items = [(v, m) for v, m in vals.items()]

        def f(T):
            return sum(v * (T & m).bit_count() for v, m in items)
        return f

    def is_symmetric(self, mu, tol=1e-9):
        mu = np.asarray(mu)
        for wp in self.wperms:
            if np.max(np.abs(mu[np.array(wp)] - mu)) > tol:
                return False
        return True

    # ---------------- pricing ----------------
    def price(self, mu, cutoff, time_limit=1e9, use_sym=None, verbose=False, max_nodes=10**9,
              ncols=1, log=None):
        """Best-first search over closed generator sets (certificate branching).
        Pops nodes in decreasing mu(T); the first feasible pop is the maximum.
        With ncols > 1, continues to collect up to ncols feasible sets with
        mu(T) > cutoff (columns).  Returns dict with
          max   : exact maximum of mu(T) over feasible T (None if not reached),
          U     : a valid upper bound on that maximum (= max if reached; else
                  top key of the queue, or cutoff if the queue holds nothing
                  above cutoff),
          found : list of (key, T, E, status) of feasible pops,
          complete : True iff U is established (not stopped by limits)."""
        f = self.make_weight(mu)
        if use_sym is None:
            use_sym = bool(self.gperms) and self.is_symmetric(mu)
        canon = self.canon if use_sym else (lambda E: E)
        t0 = time.time()
        mu_arr = np.asarray(mu, dtype=float)
        S = 0
        for w in range(self.nb):
            if mu_arr[w] > 0:
                S |= 1 << w
        self.S = S
        E0 = self.E_of(S)
        heap = [(-f(S), 0, E0)]
        seen = {(self.canon_many([E0])[0] if use_sym else E0)}
        cnt = 1
        nodes = 0
        found = []
        undecided = 0
        first = None

        def result(U, complete):
            return {'max': first, 'U': U, 'complete': complete, 'nodes': nodes, 'found': found,
                    'undecided': undecided, 'time': time.time() - t0, 'queue': len(heap), 'sym': use_sym}
        while heap:
            negk, _, E = heap[0]
            key = -negk
            if key <= cutoff + 1e-12:
                break
            if first is None and (nodes >= max_nodes or time.time() - t0 > time_limit):
                return result(key, False)
            if first is not None and (len(found) >= ncols or nodes >= max_nodes or time.time() - t0 > time_limit):
                return result(first, True)
            heapq.heappop(heap)
            nodes += 1
            T = self.T_of(E) & S
            st, info = self.feasible(E)
            if st is True or st is None:
                if st is None:
                    undecided += 1
                found.append((key, T, E, st))
                if first is None:
                    first = key
                if len(found) >= ncols:
                    return result(first, True)
                continue
            ok = info
            kids = {}
            for g in bits(self.ALLG & ~ok & ~E):
                T2 = T & self.masks[g]
                if T2 in kids:
                    continue
                k2 = f(T2)
                if k2 <= cutoff + 1e-12:
                    continue
                kids[T2] = k2
            if kids:
                Ts = list(kids)
                E2s = [self.E_of(T2) for T2 in Ts]
                keys = self.canon_many(E2s) if use_sym else E2s
                for T2, E2, c2 in zip(Ts, E2s, keys):
                    if c2 in seen:
                        continue
                    seen.add(c2)
                    cnt += 1
                    heapq.heappush(heap, (-kids[T2], cnt, E2))
            if verbose and nodes % verbose == 0:
                msg = '   nodes %d queue %d top %.5f sdps %d (%.0fs in sdp) certs %d feas %d %.0fs' % (
                    nodes, len(heap), key, self.nsdp, self.tsdp, len(self.certs), len(self.feas_sets), time.time() - t0)
                print(msg, file=log or sys.stdout, flush=True)
        if first is not None:
            return result(first, True)
        return result(cutoff, True)
