"""Independent re-implementation (verifier F2-4) of the steered-basis model for the
seven-basis configuration 'mubF6_s6:000|001|002|003|004|005'
(standard basis + diag(1,1,zeta^b) F, b = 0..5, zeta = exp(i pi/3)).

Only the ray ORDER is read from the round-one cfg file (so that word indices agree
with the track's data files); the rays themselves are rebuilt from the definition
and compared.  Everything else (special lines, word masks, cone-membership oracle,
branch-and-bound) is written from scratch here.

Cone membership  G in C(E) = cone{v v^+ : line v in E} + sum PSD(a^perp), a in E:
  * lines only: scipy NNLS distance (Lawson-Hanson active set), Frobenius norm;
  * with planes: HiGHS LP minimising the L1 residual, with each 2x2 plane block
    outer-approximated by linear cuts x+y >= n.(x-y, 2r, 2s) (|n| = 1), cuts added
    until every block is PSD.  The LP relaxation is an OUTER approximation, so an
    LP residual above tolerance proves (up to float error) infeasibility.
Different solvers/method from the track (which calls Clarabel on an SOCP).
"""
import itertools
import json
import os

import numpy as np
from scipy.optimize import nnls, linprog

CFG = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_queue1.json'
NAME = 'mubF6_s6:000|001|002|003|004|005'
SW = np.sqrt(np.array([1, 1, 1, 2, 2, 2, 2, 2, 2], dtype=float))


def hv(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag,
                     M[1, 2].real, M[1, 2].imag])


def hm(x):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = x[0], x[1], x[2]
    M[0, 1] = x[3] + 1j * x[4]
    M[0, 2] = x[5] + 1j * x[6]
    M[1, 2] = x[7] + 1j * x[8]
    M[1, 0], M[2, 0], M[2, 1] = np.conj(M[0, 1]), np.conj(M[0, 2]), np.conj(M[1, 2])
    return M


def definition_bases():
    """standard basis and diag(1,1,zeta^b) F columns, b=0..5 (unnormalised rays)"""
    w = np.exp(2j * np.pi / 3)
    z = np.exp(1j * np.pi / 3)
    F = np.array([[1, 1, 1], [1, w, w * w], [1, w * w, w ** 4]]) / np.sqrt(3)
    out = [[np.eye(3)[:, k].astype(complex) for k in range(3)]]
    for b in range(6):
        Bm = np.diag([1, 1, z ** b]) @ F
        out.append([Bm[:, k] for k in range(3)])
    return out


def same_line(u, v, tol=1e-9):
    u = u / np.linalg.norm(u)
    v = v / np.linalg.norm(v)
    return abs(abs(np.vdot(u, v)) - 1) < tol


class Model:
    def __init__(self):
        cfgs = {c['name']: c for c in json.load(open(CFG))}
        spec = cfgs[NAME]['alice']
        self.bases = [[np.array([complex(*z) for z in v]) for v in B] for B in spec]
        self.bases = [[v / np.linalg.norm(v) for v in B] for B in self.bases]
        # --- compare with the definition (up to global complex conjugation and
        #     ordering of settings/outcomes)
        D = definition_bases()
        self.def_match = {}
        for conj in (False, True):
            DD = [[np.conj(v) if conj else v for v in B] for B in D]
            ok = True
            used = set()
            for B in self.bases:
                found = None
                for j, C in enumerate(DD):
                    if j in used:
                        continue
                    if all(any(same_line(v, c) for c in C) for v in B):
                        found = j
                        break
                if found is None:
                    ok = False
                    break
                used.add(found)
            self.def_match['conj' if conj else 'plain'] = ok
        self.m = len(self.bases)
        self.rays = [v for B in self.bases for v in B]
        self.slot = [(x, o) for x in range(self.m) for o in range(3)]
        for B in self.bases:
            for a, b in itertools.combinations(B, 2):
                assert abs(np.vdot(a, b)) < 1e-12
        self.words = list(itertools.product(range(3), repeat=self.m))
        self.nw = len(self.words)
        W = np.array(self.words)
        # contains[s] = boolean over words: word contains ray s
        self.contains = [W[:, x] == o for (x, o) in self.slot]
        # special lines: perpendicular of every pair of non-parallel rays (any settings)
        lines = []
        for i, j in itertools.combinations(range(len(self.rays)), 2):
            p = np.conj(np.cross(self.rays[i], self.rays[j]))
            assert np.linalg.norm(p) > 1e-9
            p = p / np.linalg.norm(p)
            if not any(same_line(p, q, 1e-8) for q in lines):
                lines.append(p)
        self.lines = lines
        self.nl = len(lines)
        self.line_inc = [[s for s, a in enumerate(self.rays) if abs(np.vdot(a, v)) < 1e-9] for v in lines]
        # generator masks over words
        gm = []
        for inc in self.line_inc:
            mk = np.zeros(self.nw, dtype=bool)
            for s in inc:
                mk |= self.contains[s]
            gm.append(mk)
        for s in range(len(self.rays)):
            gm.append(self.contains[s].copy())
        self.gen_mask = np.array(gm)        # ng x nw
        self.ng = len(gm)
        # elig[w] = bitmask (python int) of generators hitting w
        self.elig = []
        for i in range(self.nw):
            e = 0
            for g in np.nonzero(self.gen_mask[:, i])[0]:
                e |= 1 << int(g)
            self.elig.append(e)
        # numeric generator data
        self.Lcol = np.array([SW * hv(np.outer(v, v.conj())) for v in lines]).T     # 9 x nl
        self.planeU = []
        for a in self.rays:
            # orthonormal basis of a^perp
            Q, _ = np.linalg.qr(np.column_stack([a, np.eye(3)]))
            U = Q[:, 1:3]
            assert np.allclose(U.conj().T @ a, 0, atol=1e-12)
            self.planeU.append(U)
        self.cache = {}

    def gens(self, E):
        L = [g for g in range(self.nl) if (E >> g) & 1]
        P = [g - self.nl for g in range(self.nl, self.ng) if (E >> g) & 1]
        return L, P

    # ------------------------------------------------------------- oracle
    def dist(self, E, G):
        """Frobenius distance (lines only, NNLS) or L1 hvec residual with planes
        (cutting-plane LP; outer approximation).  Returns (value, kind)."""
        key = (E, id(G))
        if key in self.cache:
            return self.cache[key]
        L, P = self.gens(E)
        # NOTE: scipy 1.18.1 nnls returned rnorm = 0 for an infeasible system in a test,
        # so the NNLS shortcut was removed; every decision uses the HiGHS LP
        # (L1 residual, exact LP for lines, cutting planes for plane blocks).
        if not L and not P:
            r = (float(np.abs(hv(G)).sum()), 'none')
        else:
            r = (self._lp_dist(L, P, G), 'lp')
        self.cache[key] = r
        return r

    def _lp_dist(self, L, P, G):
        # variables: lam (nL) >=0, per plane (x, y, r, s) free, res+ (9), res- (9)
        nL, nP = len(L), len(P)
        nv = nL + 4 * nP + 18
        Aeq = np.zeros((9, nv))
        for k, g in enumerate(L):
            v = self.lines[g]
            Aeq[:, k] = hv(np.outer(v, v.conj()))
        for k, p in enumerate(P):
            U = self.planeU[p]
            u1, u2 = U[:, 0], U[:, 1]
            o = nL + 4 * k
            Aeq[:, o] = hv(np.outer(u1, u1.conj()))
            Aeq[:, o + 1] = hv(np.outer(u2, u2.conj()))
            Aeq[:, o + 2] = hv(np.outer(u1, u2.conj()) + np.outer(u2, u1.conj()))
            Aeq[:, o + 3] = hv(1j * np.outer(u1, u2.conj()) - 1j * np.outer(u2, u1.conj()))
        Aeq[:, nL + 4 * nP:nL + 4 * nP + 9] = np.eye(9)
        Aeq[:, nL + 4 * nP + 9:] = -np.eye(9)
        beq = hv(G)
        c = np.zeros(nv)
        c[nL + 4 * nP:] = 1.0
        bounds = [(0, None)] * nL + [(None, None)] * (4 * nP) + [(0, None)] * 18
        # initial cuts: 26 directions
        K = 60
        ii = np.arange(K) + 0.5
        ph = np.arccos(1 - 2 * ii / K)
        th = np.pi * (1 + 5 ** 0.5) * ii
        dirs = [np.array([np.cos(t) * np.sin(p), np.sin(t) * np.sin(p), np.cos(p)]) for t, p in zip(th, ph)]
        cuts = {k: list(dirs) for k in range(nP)}
        for it in range(200):
            rows = []
            for k in range(nP):
                o = nL + 4 * k
                for n in cuts[k]:
                    row = np.zeros(nv)
                    # -(x+y) + n1 (x-y) + 2 n2 r + 2 n3 s <= 0
                    row[o] = -1 + n[0]
                    row[o + 1] = -1 - n[0]
                    row[o + 2] = 2 * n[1]
                    row[o + 3] = 2 * n[2]
                    rows.append(row)
            if rows:
                Aub = np.array(rows)
                res = linprog(c, A_ub=Aub, b_ub=np.zeros(len(rows)), A_eq=Aeq, b_eq=beq,
                              bounds=bounds, method='highs')
            else:
                res = linprog(c, A_eq=Aeq, b_eq=beq, bounds=bounds, method='highs')
            assert res.status == 0, res.message
            val = float(res.fun)
            if val > 1e-6:          # relaxation already infeasible-by-margin
                return val
            z = res.x
            worst = 0.0
            for k in range(nP):
                o = nL + 4 * k
                x, y, r, s = z[o:o + 4]
                vec = np.array([x - y, 2 * r, 2 * s])
                nv_ = np.linalg.norm(vec)
                viol = nv_ - (x + y)
                if viol > 1e-11:
                    worst = max(worst, viol)
                    cuts[k].append(vec / nv_)
            if worst <= 1e-11:
                return val
        return val

    def feasible(self, E, G, tol=1e-7):
        d, kind = self.dist(E, G)
        if kind == 'lp':
            return d <= 3 * tol
        return d <= tol


def mask_to_words(h):
    m = int(h, 16) if isinstance(h, str) else int(h)
    out = []
    i = 0
    while m:
        if m & 1:
            out.append(i)
        m >>= 1
        i += 1
    return out


def bb_max(model, G, mu, words, node_cap=10 ** 7, tol=1e-7):
    """Exact (up to oracle tolerance) max of mu(T) over feasible word sets T
    contained in 'words'.  Depth-first branch and bound in decreasing mu order.
    Returns (best, best_set, nodes, complete)."""
    ws = sorted(words, key=lambda w: -mu[w])
    mus = np.array([mu[w] for w in ws])
    el = [model.elig[w] for w in ws]
    n = len(ws)
    best = [0.0, []]
    nodes = [0]
    ALL = (1 << model.ng) - 1
    feas_cache = {}

    def feas(E):
        r = feas_cache.get(E)
        if r is None:
            r = model.feasible(E, G, tol)
            feas_cache[E] = r
        return r

    def rec(E, wt, start, chosen):
        nodes[0] += 1
        if nodes[0] > node_cap:
            raise RuntimeError('cap')
        # candidate words compatible at the generator level
        cand = [q for q in range(start, n) if (E & el[q])]
        suf = np.concatenate([np.cumsum(mus[cand][::-1])[::-1], [0.0]]) if cand else np.zeros(1)
        if wt + suf[0] <= best[0] + 1e-12:
            return
        for idx, q in enumerate(cand):
            E2 = E & el[q]
            if wt + suf[idx] <= best[0] + 1e-12:
                return
            if not feas(E2):
                continue
            wt2 = wt + mus[q]
            if wt2 > best[0] + 1e-12:
                best[0] = wt2
                best[1] = chosen + [ws[q]]
            rec(E2, wt2, q + 1, chosen + [ws[q]])

    try:
        rec(ALL, 0.0, 0, [])
        complete = True
    except RuntimeError:
        complete = False
    return best[0], best[1], nodes[0], complete
