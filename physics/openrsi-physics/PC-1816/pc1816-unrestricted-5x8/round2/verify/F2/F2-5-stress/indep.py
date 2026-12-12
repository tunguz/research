#!/usr/bin/env python3
"""Independent re-implementation (F2-5 stress verification) of the union-family
pricing for the seven-basis Fourier configuration.

Only the Alice ray ORDER is taken from the track's geom.py (so that word indices
match the track's duals).  The rays are re-checked against the definition
(standard basis + diag(1,1,zeta^b) F, b = 0..5, steered = complex conjugate),
and special lines, planes, eligibility masks and the cone oracle are rebuilt
from scratch here.

Oracle: rho(E) = min ||3G - I||_F  s.t.  G in C(E), Tr G = 1 [, Tr(H_i G) >= 0]
(one SOCP per generator set E, solved with Clarabel; independent assembly).
T is feasible in ball(r) [n W'] iff rho(E(T)) <= r (+ tol).  Solver failures are
recorded and treated as FEASIBLE (conservative when checking an upper bound U
on max mu(T)).  Numerical only.
"""
import itertools
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
import clarabel

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform'
sys.path.insert(0, os.path.join(HERE, 'repro'))   # copy of the track geom.py (CFG path fixed); used for ray ORDER only


def phi(M):
    """orthonormal real coordinates of a Hermitian 3x3 matrix"""
    s = np.sqrt(2.0)
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     s * M[0, 1].real, s * M[0, 1].imag, s * M[0, 2].real, s * M[0, 2].imag,
                     s * M[1, 2].real, s * M[1, 2].imag])


def phiinv(x):
    s = np.sqrt(2.0)
    M = np.diag(np.array(x[:3], dtype=complex))
    M[0, 1] = (x[3] + 1j * x[4]) / s
    M[0, 2] = (x[5] + 1j * x[6]) / s
    M[1, 2] = (x[7] + 1j * x[8]) / s
    M[1, 0], M[2, 0], M[2, 1] = np.conj(M[0, 1]), np.conj(M[0, 2]), np.conj(M[1, 2])
    return M


class Geo:
    def __init__(self):
        import geom as tg   # track geometry: ray order only
        g = tg.Geometry()
        self.rays = [np.asarray(v, dtype=complex) / np.linalg.norm(v) for v in g.rays_f]
        self.m = 7
        # --- check rays against the definition
        z = np.exp(1j * np.pi / 3)
        w = np.exp(2j * np.pi / 3)
        Fm = np.array([[w ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
        defb = [np.eye(3, dtype=complex)] + [np.diag([1, 1, z ** b]) @ Fm for b in range(6)]
        deflines = [np.conj(B[:, k]) for B in defb for k in range(3)]
        def same(u, v):
            return abs(abs(np.vdot(u, v)) - 1) < 1e-9
        for v in self.rays:
            assert sum(same(v, u) for u in deflines) == 1
        for u in deflines:
            assert sum(same(v, u) for v in self.rays) == 1
        for x in range(7):
            for i, j in itertools.combinations(range(3), 2):
                assert abs(np.vdot(self.rays[3 * x + i], self.rays[3 * x + j])) < 1e-9
        self.nr = 21
        self.words = list(itertools.product(range(3), repeat=7))
        self.nw = len(self.words)
        # --- special lines: common perpendicular of any two distinct rays
        lines = []
        for i, j in itertools.combinations(range(21), 2):
            v = np.conj(np.cross(self.rays[i], self.rays[j]))
            v = v / np.linalg.norm(v)
            if not any(same(v, u) for u in lines):
                lines.append(v)
        self.lines = lines
        self.nl = len(lines)
        self.line_inc = [[s for s in range(21) if abs(np.vdot(self.rays[s], v)) < 1e-9] for v in lines]
        assert all(len(I) >= 2 for I in self.line_inc)
        # planes a^perp: orthonormal basis via SVD
        self.planes = []
        for a in self.rays:
            u, s, vh = np.linalg.svd(a.reshape(1, 3).conj())
            B = vh.conj().T[:, 1:]          # columns orthogonal to a (w.r.t. <a, x> = a^H x)
            assert np.allclose(a.conj() @ B, 0, atol=1e-12)
            self.planes.append(B)
        # --- eligibility masks per word: generator ids 0..nl-1 lines, nl..nl+20 planes
        self.ng = self.nl + 21
        self.elig = []
        for wd in self.words:
            slots = [3 * x + o for x, o in enumerate(wd)]
            e = 0
            for l, I in enumerate(self.line_inc):
                if any(s in I for s in slots):
                    e |= 1 << l
            for s in slots:
                e |= 1 << (self.nl + s)
            self.elig.append(e)
        # generator columns in phi coordinates
        self.Lcol = [phi(np.outer(v, v.conj())) for v in self.lines]
        self.Pcol = []
        for B in self.planes:
            u1, u2 = B[:, 0], B[:, 1]
            self.Pcol.append(np.array([phi(np.outer(u1, u1.conj())), phi(np.outer(u2, u2.conj())),
                                       phi(np.outer(u1, u2.conj()) + np.outer(u2, u1.conj())),
                                       phi(1j * np.outer(u1, u2.conj()) - 1j * np.outer(u2, u1.conj()))]).T)

    def gens(self, E):
        L = [l for l in range(self.nl) if (E >> l) & 1]
        P = [p for p in range(21) if (E >> (self.nl + p)) & 1]
        return L, P

    def closure(self, E):
        return [i for i in range(self.nw) if (self.elig[i] & E) == E]


SET = clarabel.DefaultSettings()
SET.verbose = False
SET.max_iter = 400
SET.tol_gap_abs = 1e-10
SET.tol_gap_rel = 1e-10
SET.tol_feas = 1e-10
SET.direct_solve_method = 'qdldl'   # single-threaded LDL (auto may pick multithreaded faer)
SET.max_threads = 1


class Rho:
    """rho(E) = min ||3G - I||_F over G in C(E), Tr G = 1, Tr(H_i G) >= 0."""

    def __init__(self, geo, cuts=None):
        self.geo = geo
        self.Hphi = np.array([phi(H / np.linalg.norm(H)) for H in cuts]) if cuts else np.zeros((0, 9))
        self.cache = {}
        self.fail = {}
        self.calls = 0

    def colmat(self, E):
        L, P = self.geo.gens(E)
        cols = [self.geo.Lcol[l].reshape(9, 1) for l in L] + [self.geo.Pcol[p] for p in P]
        return L, P, np.hstack(cols)

    def solve(self, E, want_G=False):
        L, P, M = self.colmat(E)
        nL, nP = len(L), len(P)
        nc = nL + 4 * nP
        n = nc + 1
        it = nc
        A, b, K = [], [], []
        tr = np.zeros((1, n))
        tr[0, :nc] = M[:3, :].sum(axis=0)
        A.append(tr); b.append([1.0]); K.append(clarabel.ZeroConeT(1))
        nh = self.Hphi.shape[0]
        if nL + nh:
            B = np.zeros((nL + nh, n))
            B[:nL, :nL] = -np.eye(nL)
            if nh:
                B[nL:, :nc] = -np.einsum('ij,jk->ik', self.Hphi, M, optimize=False)
            A.append(B); b.append(np.zeros(nL + nh)); K.append(clarabel.NonnegativeConeT(nL + nh))
        for k in range(nP):
            B = np.zeros((4, n))
            o = nL + 4 * k
            B[0, o:o + 2] = [-1, -1]
            B[1, o:o + 2] = [-1, 1]
            B[2, o + 2] = -2
            B[3, o + 3] = -2
            A.append(B); b.append(np.zeros(4)); K.append(clarabel.SecondOrderConeT(4))
        B = np.zeros((10, n))
        B[0, it] = -1
        B[1:, :nc] = -3 * M
        A.append(B); b.append(np.concatenate([[0.0], -phi(np.eye(3))])); K.append(clarabel.SecondOrderConeT(10))
        Am = sp.csc_matrix(np.vstack(A))
        bm = np.concatenate([np.asarray(x, dtype=float) for x in b])
        q = np.zeros(n)
        q[it] = 1.0
        sol = clarabel.DefaultSolver(sp.csc_matrix((n, n)), q, Am, bm, K, SET).solve()
        st = str(sol.status)
        self.calls += 1
        if st == 'Solved' or st == 'AlmostSolved':
            x = np.array(sol.x)
            G = phiinv(np.einsum('ij,j->i', M, x[:nc], optimize=False)) if want_G else None
            return float(x[it]), st, G, x
        if 'PrimalInfeasible' in st:
            return np.inf, st, None, None
        return np.nan, st, None, None

    def rho(self, E):
        if E in self.cache:
            return self.cache[E]
        if E == 0:
            self.cache[E] = np.inf
            return np.inf
        r, st, _, _ = self.solve(E)
        if np.isnan(r):
            self.fail[E] = st
        self.cache[E] = r
        return r


def price(geo, mu, oracle, r, tol=1e-7, node_cap=10 ** 7, words_subset=None):
    """exact (up to the oracle) max mu(T) over T with rho(E(T)) <= r + tol.
    nan (solver failure) is treated as feasible."""
    words = [i for i in np.argsort(-mu) if mu[i] > 1e-12]
    if words_subset is not None:
        words = [w for w in words if w in set(words_subset)]
    best = [0.0, None, []]
    nodes = [0]

    def feas(E):
        v = oracle.rho(E)
        return bool(np.isnan(v) or (np.isfinite(v) and v <= r + tol))   # inf (infeasible) never passes, even for r = inf

    def dfs(E, wT, T, cand):
        nodes[0] += 1
        if nodes[0] > node_cap:
            raise RuntimeError('node cap')
        fc = []
        for w in cand:
            E2 = E & geo.elig[w]
            if E2 and feas(E2):
                fc.append(w)
        suf = np.cumsum([mu[w] for w in fc][::-1])[::-1] if fc else []
        for i, w in enumerate(fc):
            if wT + suf[i] <= best[0] + 1e-12:
                break
            E2 = E & geo.elig[w]
            wT2 = wT + mu[w]
            if wT2 > best[0] + 1e-12:
                best[0], best[1], best[2] = wT2, E2, T + [w]
            dfs(E2, wT2, T + [w], fc[i + 1:])

    allE = (1 << geo.ng) - 1
    dfs(allE, 0.0, [], words)
    return best[0], best[1], best[2], nodes[0]


def load_mu(path, nw):
    d = json.load(open(path))
    mu = np.zeros(nw)
    for k, v in d['mu'].items():
        mu[int(k)] = v
    return mu


def load_cuts(path):
    from_h = []
    for c in json.load(open(path))['cuts']:
        x = c['H']
        M = np.zeros((3, 3), dtype=complex)
        M[0, 0], M[1, 1], M[2, 2] = x[0], x[1], x[2]
        M[0, 1] = x[3] + 1j * x[4]
        M[0, 2] = x[5] + 1j * x[6]
        M[1, 2] = x[7] + 1j * x[8]
        M[1, 0], M[2, 0], M[2, 1] = np.conj(M[0, 1]), np.conj(M[0, 2]), np.conj(M[1, 2])
        from_h.append(M)
    return from_h
