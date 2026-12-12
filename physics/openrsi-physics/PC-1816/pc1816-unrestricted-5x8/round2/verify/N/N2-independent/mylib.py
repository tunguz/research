#!/usr/bin/env python3
"""Independent re-implementation (verifier N2-independent) of the any-state
model, written from the model description only (not from track N's code).

Only the ray LIBRARIES are imported from round one (search/library_sweep.py),
as input data.  Everything else (words, special lines, cones, W model,
column generation, pricing) is coded here.

Conventions: Hermitian 3x3 matrices <-> 9 reals
  hv(M) = [M00, M11, M22, Re M01, Im M01, Re M02, Im M02, Re M12, Im M12].
2x2 Hermitian PSD blocks are imposed through the REAL 4x4 embedding
[[Re Q, -Im Q], [Im Q, Re Q]] >= 0 (Clarabel PSDTriangleConeT(4)), i.e. a
different cone than the second-order-cone formulation used by track N.
All results are NUMERICAL (floating point).
"""
import itertools
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
import clarabel

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS  # noqa: E402  (input data only)

S2 = np.sqrt(2.0)
DW = np.array([1, 1, 1, 2, 2, 2, 2, 2, 2], dtype=float)  # tr(A B) = sum DW * hv(A) * hv(B)


def hv(M):
    M = np.asarray(M)
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag,
                     M[1, 2].real, M[1, 2].imag])


def hm(v):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    for k, (i, j) in enumerate([(0, 1), (0, 2), (1, 2)]):
        M[i, j] = v[3 + 2 * k] + 1j * v[4 + 2 * k]
        M[j, i] = np.conj(M[i, j])
    return M


def plane_map(a):
    """9x4 matrix: q = (p, s, x, y) -> hv(B Q B^dag), Q = [[p, x+iy], [x-iy, s]],
    B = orthonormal basis of a^perp."""
    a = a / np.linalg.norm(a)
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    b1, b2 = vh[1].conj(), vh[2].conj()
    assert abs(np.vdot(a, b1)) < 1e-12 and abs(np.vdot(a, b2)) < 1e-12
    o11 = np.outer(b1, b1.conj())
    o22 = np.outer(b2, b2.conj())
    o12 = np.outer(b1, b2.conj())
    o21 = np.outer(b2, b1.conj())
    return np.array([hv(o11), hv(o22), hv(o12 + o21), hv(1j * (o12 - o21))]).T


# svec (Clarabel: upper triangle, column-major, off-diagonal * sqrt 2) of the
# real 4x4 embedding of Q = [[p, x+iy], [x-iy, s]]:
#   M = [[p, x, 0, -y], [x, s, y, 0], [0, y, p, x], [-y, 0, x, s]]
SVEC4 = np.array([
    [1, 0, 0, 0],        # (0,0) p
    [0, 0, S2, 0],       # (0,1) x
    [0, 1, 0, 0],        # (1,1) s
    [0, 0, 0, 0],        # (0,2) 0
    [0, 0, 0, S2],       # (1,2) y
    [1, 0, 0, 0],        # (2,2) p
    [0, 0, 0, -S2],      # (0,3) -y
    [0, 0, 0, 0],        # (1,3) 0
    [0, 0, S2, 0],       # (2,3) x
    [0, 1, 0, 0],        # (3,3) s
])


def svec6_of_hv():
    """21x9 matrix: hv(H) -> svec of the real 6x6 embedding [[R, -J], [J, R]]."""
    rows = []
    def entry(i, j, k):
        # value of embedding entry (i, j) as linear functional of hv
        e = np.zeros(9)
        H = hm(np.eye(9)[k])
        R, J = H.real, H.imag
        E = np.block([[R, -J], [J, R]])
        return E[i, j]
    for j in range(6):
        for i in range(j + 1):
            r = np.array([entry(i, j, k) for k in range(9)])
            rows.append(r * (1.0 if i == j else S2))
    return np.array(rows)


SVEC6 = svec6_of_hv()


def get_alice(lib, idx):
    rays = LS.library(lib)
    bases = LS.bases_of(rays)
    A = []
    for b in idx:
        B = [np.asarray(rays[i], dtype=complex) for i in bases[b]]
        B = [v / np.linalg.norm(v) for v in B]
        M = np.array(B)
        assert np.allclose(M.conj() @ M.T, np.eye(3), atol=1e-9), (lib, b)
        A.append(B)
    return A


def bits(m):
    out = []
    i = 0
    while m:
        if m & 1:
            out.append(i)
        m >>= 1
        i += 1
    return out


class Cfg:
    def __init__(self, lib, idx, tol=1e-9):
        self.lib, self.idx = lib, list(idx)
        A = get_alice(lib, idx)
        self.A, self.m = A, len(A)
        R, slot = [], {}
        for x in range(self.m):
            for o in range(3):
                a = A[x][o]
                j = None
                for k, r in enumerate(R):
                    if abs(abs(np.vdot(r, a)) - 1) < tol:
                        j = k
                        break
                if j is None:
                    R.append(a)
                    j = len(R) - 1
                slot[(x, o)] = j
        self.R, self.slot = R, slot
        self.words = list(itertools.product(range(3), repeat=self.m))
        self.nb = len(self.words)
        self.wrays = [[slot[(x, w[x])] for x in range(self.m)] for w in self.words]
        # special lines: common perpendiculars of ANY two non-parallel rays
        # (this includes basis vectors themselves = perpendicular of two rays of
        # the same basis; extra generators only enlarge the cones, i.e. they
        # are conservative for lower bounds)
        S = []
        for i in range(len(R)):
            for j in range(i + 1, len(R)):
                v = np.conj(np.cross(R[i], R[j]))
                n = np.linalg.norm(v)
                if n < 1e-9:
                    continue
                v = v / n
                if any(abs(abs(np.vdot(s, v)) - 1) < tol for s in S):
                    continue
                S.append(v)
        self.S = S
        O = np.array([[abs(np.vdot(s, r)) < 1e-9 for r in R] for s in S])
        self.O = O
        self.wL, self.wA = [], []
        for wr in self.wrays:
            Lm = 0
            for k in range(len(S)):
                if O[k, wr].any():
                    Lm |= (1 << k)
            Am = 0
            for j in wr:
                Am |= (1 << j)
            self.wL.append(Lm)
            self.wA.append(Am)
        self.ALL_L = (1 << len(S)) - 1
        self.ALL_A = (1 << len(R)) - 1
        self.gS = [hv(np.outer(s, s.conj())) for s in S]
        self.gR = [plane_map(r) for r in R]
        self.Svec = [np.asarray(s) for s in S]

    # ---------------------------------------------------------------
    def member_eps(self, Gh, Lm, Am):
        """min eps >= 0 with G + eps*I in cone{v v^dag : v in Lm} + sum_{a in Am} PSD(a^perp).
        Returns +inf if infeasible (Clarabel), else eps."""
        Ls, As = bits(Lm), bits(Am)
        k, j = len(Ls), len(As)
        # rank test: generators must span C^3 (G + eps I is full rank)
        vecs = [self.Svec[l] for l in Ls]
        for r in As:
            _, _, vh = np.linalg.svd(self.R[r].conj()[None, :])
            vecs += [vh[1].conj(), vh[2].conj()]
        if len(vecs) < 3 or np.linalg.matrix_rank(np.array(vecs), tol=1e-8) < 3:
            return np.inf
        nv = 1 + k + 4 * j
        Aeq = np.zeros((9, nv))
        Aeq[:, 0] = -hv(np.eye(3))
        for q, l in enumerate(Ls):
            Aeq[:, 1 + q] = self.gS[l]
        for q, r in enumerate(As):
            Aeq[:, 1 + k + 4 * q:1 + k + 4 * q + 4] = self.gR[r]
        blocks = [Aeq]
        bvec = [Gh]
        cones = [clarabel.ZeroConeT(9)]
        # eps >= 0, c >= 0
        Nn = np.zeros((1 + k, nv))
        for t in range(1 + k):
            Nn[t, t] = -1.0
        blocks.append(Nn)
        bvec.append(np.zeros(1 + k))
        cones.append(clarabel.NonnegativeConeT(1 + k))
        for q in range(j):
            P = np.zeros((10, nv))
            P[:, 1 + k + 4 * q:1 + k + 4 * q + 4] = -SVEC4
            blocks.append(P)
            bvec.append(np.zeros(10))
            cones.append(clarabel.PSDTriangleConeT(4))
        Am_ = sp.csc_matrix(np.vstack(blocks))
        b = np.concatenate(bvec)
        qv = np.zeros(nv)
        qv[0] = 1.0
        Pm = sp.csc_matrix((nv, nv))
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.tol_gap_abs = 1e-10
        st.tol_gap_rel = 1e-10
        st.tol_feas = 1e-10
        sol = clarabel.DefaultSolver(Pm, qv, Am_, b, cones, st).solve()
        s = str(sol.status)
        if 'Infeasible' in s:
            return np.inf
        if 'Solved' in s:
            return max(0.0, sol.x[0])
        # inaccurate: return the value if available
        try:
            return max(0.0, sol.x[0]) if np.isfinite(sol.x[0]) else np.inf
        except Exception:
            return np.inf

    def sig(self, T):
        Lm, Am = self.ALL_L, self.ALL_A
        for w in T:
            Lm &= self.wL[w]
            Am &= self.wA[w]
        return Lm, Am


class PointOracle:
    """Feasibility of word sets at a fixed G (trace normalised to 1)."""

    def __init__(self, cfg, G, tol=1e-7):
        self.cfg = cfg
        G = np.asarray(G, dtype=complex)
        G = (G + G.conj().T) / 2
        G = G / np.trace(G).real
        self.G = G
        self.Gh = hv(G)
        self.tol = tol
        self.cache = {}
        self.ncalls = 0

    def feas_sig(self, Lm, Am):
        key = (Lm, Am)
        r = self.cache.get(key)
        if r is None:
            self.ncalls += 1
            e = self.cfg.member_eps(self.Gh, Lm, Am)
            r = e <= self.tol
            self.cache[key] = r
        return r

    def feas(self, T):
        return self.feas_sig(*self.cfg.sig(T))


def price(oracle, mu, deadline, collect=40, thresh=1.0):
    """Exact (if not timed out) max mu(T) over word sets T feasible at the oracle's G.
    DFS over words in decreasing mu with signature memoisation."""
    cfg = oracle.cfg
    order = [w for w in np.argsort(-mu, kind='stable') if mu[w] > 1e-12]
    wts = np.array([mu[w] for w in order])
    suf = np.concatenate([np.cumsum(wts[::-1])[::-1], [0.0]])
    best = [0.0, []]
    found = []
    timed_out = [False]
    nodes = [0]

    def rec(pos, T, wT, Lm, Am):
        nodes[0] += 1
        if wT > best[0] + 1e-12:
            best[0], best[1] = wT, list(T)
        if wT > thresh + 1e-9 and len(found) < 10 ** 5:
            found.append((wT, tuple(T)))
        if time.time() > deadline:
            timed_out[0] = True
            return
        for i in range(pos, len(order)):
            if wT + suf[i] <= best[0] + 1e-12:
                return
            w = order[i]
            Lm2, Am2 = Lm & cfg.wL[w], Am & cfg.wA[w]
            if (Lm2 == Lm and Am2 == Am) or oracle.feas_sig(Lm2, Am2):
                T.append(w)
                rec(i + 1, T, wT + wts[i], Lm2, Am2)
                T.pop()
                if timed_out[0]:
                    return

    rec(0, [], 0.0, cfg.ALL_L, cfg.ALL_A)
    found.sort(key=lambda t: -t[0])
    return best[0], best[1], found[:collect], (not timed_out[0]), nodes[0]


def extend(oracle, T, order=None):
    """Greedy maximal extension of a feasible word set."""
    cfg = oracle.cfg
    T = list(T)
    Lm, Am = cfg.sig(T)
    S = set(T)
    rng = range(cfg.nb) if order is None else order
    for w in rng:
        if w in S:
            continue
        Lm2, Am2 = Lm & cfg.wL[w], Am & cfg.wA[w]
        if (Lm2 == Lm and Am2 == Am) or oracle.feas_sig(Lm2, Am2):
            T.append(w)
            S.add(w)
            Lm, Am = Lm2, Am2
    return T


def master(cols, nb):
    """Fractional cover LP.  Returns (value, mu (dual), x (primal))."""
    from scipy.optimize import linprog
    nc = len(cols)
    rows, cidx = [], []
    for c, T in enumerate(cols):
        for w in T:
            rows.append(c)
            cidx.append(w)
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cidx)), shape=(nc, nb))
    res = linprog(-np.ones(nb), A_ub=A, b_ub=np.ones(nc), bounds=(0, None), method='highs')
    assert res.status == 0, res.message
    mu = np.maximum(res.x, 0.0)
    x = np.maximum(-res.ineqlin.marginals, 0.0)
    return float(-res.fun), mu, x


def column_generation(oracle, seconds=120, target=None, log=None, price_seconds=60, init_cols=None):
    cfg = oracle.cfg
    nb = cfg.nb
    t0 = time.time()
    cols = []
    seen = set()
    # initial columns: maximal extensions of singletons (only feasible ones)
    if init_cols:
        for T in init_cols:
            if oracle.feas(T):
                T2 = tuple(sorted(extend(oracle, T)))
                if T2 not in seen:
                    seen.add(T2)
                    cols.append(T2)
    covered = set(w for T in cols for w in T)
    rng = np.random.default_rng(0)
    for w in range(nb):
        if w in covered:
            continue
        if not oracle.feas([w]):
            return {'status': 'singleton_infeasible', 'word': w}
        order = list(rng.permutation(nb))
        T2 = tuple(sorted(extend(oracle, [w], order)))
        if T2 not in seen:
            seen.add(T2)
            cols.append(T2)
        covered.update(T2)
    best_lb, hist = 0.0, []
    out = {}
    while True:
        val, mu, x = master(cols, nb)
        dl = min(time.time() + price_seconds, t0 + seconds)
        U, bestT, found, exact, nodes = price(oracle, mu, dl)
        lb = float(mu.sum() / max(1.0, U)) if exact else None
        if lb is not None:
            best_lb = max(best_lb, lb)
        rec = {'it': len(hist), 'lp': val, 'U': U, 'exact': exact, 'lb': lb, 'best_lb': best_lb,
               'ncols': len(cols), 'nodes': nodes, 'sdp': oracle.ncalls, 't': round(time.time() - t0, 1)}
        hist.append(rec)
        if log:
            print(rec, file=log, flush=True)
        if exact and U <= 1 + 1e-7:
            out['converged'] = True
            best_lb = max(best_lb, val)
            break
        if target is not None and best_lb > target + 1e-6:
            out['converged'] = False
            break
        if time.time() - t0 > seconds:
            out['converged'] = False
            break
        new = 0
        for wt, T in found:
            T2 = tuple(sorted(extend(oracle, T)))
            if T2 not in seen:
                seen.add(T2)
                cols.append(T2)
                new += 1
        if new == 0:
            if bestT:
                T2 = tuple(sorted(extend(oracle, bestT)))
                if T2 not in seen:
                    seen.add(T2)
                    cols.append(T2)
                    new = 1
        if new == 0:
            out['converged'] = False
            out['stall'] = True
            break
    val, mu, x = master(cols, nb)
    out.update({'lp_upper': val, 'best_lb': best_lb, 'iters': len(hist), 'hist_tail': hist[-3:],
                'time': round(time.time() - t0, 1), 'ncols': len(cols)})
    out['_cols'] = cols
    out['_x'] = x
    out['_mu'] = mu
    return out


def member_dist(cfg, Gh, Lm, Am):
    """min t >= 0 such that some element G' of cone{v v^dag : v in Lm} + sum_{a in Am} PSD(a^perp)
    has |hv(G') - hv(G)|_inf <= t.  (+inf if no generators / rank-deficient span.)"""
    Ls, As = bits(Lm), bits(Am)
    k, j = len(Ls), len(As)
    vecs = [cfg.Svec[l] for l in Ls]
    for r in As:
        _, _, vh = np.linalg.svd(cfg.R[r].conj()[None, :])
        vecs += [vh[1].conj(), vh[2].conj()]
    if len(vecs) < 3 or np.linalg.matrix_rank(np.array(vecs), tol=1e-8) < 3:
        return np.inf
    nv = 1 + k + 4 * j
    Mg = np.zeros((9, nv))
    for q, l in enumerate(Ls):
        Mg[:, 1 + q] = cfg.gS[l]
    for q, r in enumerate(As):
        Mg[:, 1 + k + 4 * q:1 + k + 4 * q + 4] = cfg.gR[r]
    ones = np.zeros((9, nv)); ones[:, 0] = 1.0
    # s = b - A x >= 0 :  hv(G) - (Mg x - t) >= 0  and  -hv(G) + (Mg x + t) >= 0
    A1 = Mg - ones          # Mg x - t <= hv(G)
    A2 = -Mg - ones         # -Mg x - t <= -hv(G)
    Nn = np.zeros((1 + k, nv))
    for t_ in range(1 + k):
        Nn[t_, t_] = -1.0
    blocks = [A1, A2, Nn]
    bvec = [Gh, -Gh, np.zeros(1 + k)]
    cones = [clarabel.NonnegativeConeT(18 + 1 + k)]
    for q in range(j):
        P = np.zeros((10, nv))
        P[:, 1 + k + 4 * q:1 + k + 4 * q + 4] = -SVEC4
        blocks.append(P)
        bvec.append(np.zeros(10))
        cones.append(clarabel.PSDTriangleConeT(4))
    A = sp.csc_matrix(np.vstack(blocks))
    b = np.concatenate(bvec)
    qv = np.zeros(nv); qv[0] = 1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = 1e-11; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), qv, A, b, cones, st).solve()
    s = str(sol.status)
    if 'Infeasible' in s:
        return np.inf
    try:
        v = float(sol.x[0])
    except Exception:
        return np.inf
    return max(0.0, v) if np.isfinite(v) else np.inf


class DistOracle(PointOracle):
    """Feasible iff the cone of T comes within inf-distance tol of G (optimistic for
    numerically computed points; used only for adversarial searches)."""

    def feas_sig(self, Lm, Am):
        key = (Lm, Am)
        r = self.cache.get(key)
        if r is None:
            self.ncalls += 1
            r = member_dist(self.cfg, self.Gh, Lm, Am) <= self.tol
            self.cache[key] = r
        return r
