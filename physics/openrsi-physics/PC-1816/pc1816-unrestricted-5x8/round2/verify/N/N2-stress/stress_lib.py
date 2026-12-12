#!/usr/bin/env python3
"""N2 stress verification helpers (skeptic, round two).

GenCone: an INDEPENDENT, deliberately generous cone test.  Instead of a
feasibility status, it minimises the Frobenius distance between cone(E) and
G (fixed-G mode) or between cone(E) and the outer approximation W'' (box +
linear cuts + optional exact word constraints; robust mode).  The problem is
always feasible, so solver status trouble cannot produce a false 'infeasible'.
A set is accepted when the distance is <= eps (default 1e-6 * tr G): this can
only ENLARGE the pricing maximum U, i.e. make Farley bounds smaller (safer).
NUMERICAL (Clarabel).
"""
import heapq
import os
import sys
import time
import warnings

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import scipy.sparse as sp

ANY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
for p in (ANY, os.path.join(ROOT, 'search'), os.path.join(ROOT, 'attack/povm/families')):
    if p not in sys.path:
        sys.path.insert(0, p)
warnings.filterwarnings('ignore')
import clarabel  # noqa: E402
import core  # noqa: E402  (only hvec/hmat/line_vec/block_matrix helpers)
import povm_check as PC  # noqa: E402

SQDW = np.sqrt(core.DW)


class GenCone(PC.Cone):
    def __init__(self, C, G=None, box=None, cuts=None, wgeo=None, wwords=None, eps=1e-6, pad=1e-7):
        super().__init__(C, None)
        self.Gfix = None if G is None else np.asarray(G, dtype=complex)
        if self.Gfix is not None:
            self.Gfix = self.Gfix / np.trace(self.Gfix).real   # trace 1 everywhere here
        self.box = box or []
        self.cuts = list(cuts or [])
        self.wgeo = wgeo
        self.wwords = list(wwords or [])
        self.eps = eps
        self.pad = pad
        self.Lvec = [core.line_vec(v) for v in self.lines]
        self.Pmat = [core.block_matrix(U) for U in self.planes]
        self.dist = {}
        self.nsolve = 0
        self.status_count = {}

    def distance(self, E):
        if E in self.dist:
            return self.dist[E]
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        d = self._solve(Ls, Ps) if idx else np.inf
        self.dist[E] = d
        return d

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        ok = self.distance(E) <= self.eps
        self.cache[E] = ok
        return ok

    def _solve(self, Ls, Ps, want_G=False):
        nL, nP = len(Ls), len(Ps)
        robust = self.Gfix is None
        m = self.C.m
        nww = len(self.wwords) if robust else 0
        ng = 9 if robust else 0
        g0 = nL + 4 * nP
        w0 = g0 + ng
        s0 = w0 + 4 * m * nww
        nvar = s0 + 1
        rows, cols, vals, b = [], [], [], []
        cones = []
        r = 0
        nzero = 0
        if robust:
            for i in range(3):
                rows.append(r); cols.append(g0 + i); vals.append(1.0)
            b.append(1.0); r += 1; nzero += 1
            for qi, wi in enumerate(self.wwords):
                w = self.wgeo.words[wi]
                for x in range(m):
                    Bm = self.wgeo.B[(x, w[x])]
                    c0 = w0 + 4 * (qi * m + x)
                    for i in range(9):
                        for j in range(4):
                            if Bm[i, j] != 0:
                                rows.append(r + i); cols.append(c0 + j); vals.append(Bm[i, j])
                for i in range(9):
                    rows.append(r + i); cols.append(g0 + i); vals.append(-1.0)
                b.extend([0.0] * 9); r += 9; nzero += 9
        if nzero:
            cones.append(clarabel.ZeroConeT(nzero))
        nn = 0
        for q in range(nL):
            rows.append(r + nn); cols.append(q); vals.append(-1.0); b.append(0.0); nn += 1
        if robust:
            for cvec in self.cuts:
                for i in range(9):
                    if cvec[i] != 0:
                        rows.append(r + nn); cols.append(g0 + i); vals.append(-cvec[i])
                b.append(1e-8); nn += 1
            for D, lo, hi in self.box:
                dv = core.DW * core.hvec(D)
                for i in range(9):
                    if dv[i] != 0:
                        rows.append(r + nn); cols.append(g0 + i); vals.append(dv[i])
                b.append(hi + self.pad); nn += 1
                for i in range(9):
                    if dv[i] != 0:
                        rows.append(r + nn); cols.append(g0 + i); vals.append(-dv[i])
                b.append(-lo + self.pad); nn += 1
        if nn:
            cones.append(clarabel.NonnegativeConeT(nn))
            r += nn
        # distance SOC: (s, sqrt(DW) * (L c + B y - g))
        rows.append(r); cols.append(s0); vals.append(-1.0); b.append(0.0)
        for i in range(9):
            rr = r + 1 + i
            for q, gq in enumerate(Ls):
                if self.Lvec[gq][i] != 0:
                    rows.append(rr); cols.append(q); vals.append(-SQDW[i] * self.Lvec[gq][i])
            for q, p in enumerate(Ps):
                Bm = self.Pmat[p]
                for j in range(4):
                    if Bm[i, j] != 0:
                        rows.append(rr); cols.append(nL + 4 * q + j); vals.append(-SQDW[i] * Bm[i, j])
            if robust:
                rows.append(rr); cols.append(g0 + i); vals.append(SQDW[i])
                b.append(0.0)
            else:
                b.append(-SQDW[i] * core.hvec(self.Gfix)[i])
        r += 10
        cones.append(clarabel.SecondOrderConeT(10))
        for q in range(nP):
            for j in range(4):
                rows.append(r + j); cols.append(nL + 4 * q + j); vals.append(-1.0); b.append(0.0)
            r += 4
            cones.append(clarabel.SecondOrderConeT(4))
        for qi in range(nww):
            for x in range(m):
                c0 = w0 + 4 * (qi * m + x)
                for j in range(4):
                    rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
                r += 4
                cones.append(clarabel.SecondOrderConeT(4))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        q = np.zeros(nvar); q[s0] = 1.0
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.max_iter = 300
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
        solver = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q, A, np.array(b), cones, st)
        sol = solver.solve()
        self.nsolve += 1
        status = str(sol.status).split('.')[-1]
        self.status_count[status] = self.status_count.get(status, 0) + 1
        if status in ('Solved', 'AlmostSolved'):
            d = max(0.0, float(sol.obj_val))
        else:
            # be generous: unknown status -> treat as feasible (distance 0) and log it
            d = 0.0
        if want_G and robust:
            x = np.array(sol.x)
            return d, core.hmat(x[g0:g0 + 9])
        return d


def price(C, mu, cone, node_budget=10 ** 7, deadline=None):
    """Best-first branch and bound for max mu(T) over cone-feasible word sets
    (same algorithm as attack/povm/families/cg_farley.price_best_first).
    Returns (best, bestT, U, nodes, exact); U >= max mu(T) always."""
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    elig = {}
    for w in words:
        e = 0
        for g, mk in enumerate(cone.masks):
            if (mk >> w) & 1:
                e |= 1 << g
        elig[w] = e
    allE = (1 << len(cone.masks)) - 1
    best, bestT = 0.0, None
    heap = [(-float(sum(mu[w] for w in words)), 0.0, 0, (), allE)]
    nodes = 0
    while heap:
        negb, wT, pos, T, E = heapq.heappop(heap)
        bnd = -negb
        if bnd <= best + 1e-12:
            return best, bestT, best, nodes, True
        nodes += 1
        if nodes > node_budget or (deadline is not None and time.time() > deadline):
            return best, bestT, max(best, bnd), nodes, False
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not cone.feasible(E2):
                continue
            wT2 = wT + mu[w]
            T2 = T + (w,)
            if wT2 > best:
                best, bestT = wT2, (T2, E2)
            rest = 0.0
            for w2 in words[q + 1:]:
                if E2 & elig[w2]:
                    rest += mu[w2]
            b2 = wT2 + rest
            if b2 > best + 1e-12:
                heapq.heappush(heap, (-b2, wT2, q + 1, T2, E2))
    return best, bestT, best, nodes, True
