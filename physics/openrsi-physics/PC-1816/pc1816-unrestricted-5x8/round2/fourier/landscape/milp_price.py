#!/usr/bin/env python3
"""MILP pricing for the all-POVM column generation at a fixed G.
max sum_w mu_w z_w  s.t.  z_w <= 1 - y_g  (g not eligible for w),
G = sum_lines c_l v_l v_l^* + sum_planes U_p X_p U_p^*,  c_l <= M_l y_l,
Tr X_p <= Tr G y_p, X_p in an OUTER polyhedral approximation of PSD(2x2).
The optimum (and HiGHS's dual bound) is a valid UPPER bound on
max{mu(T): T feasible at G} because the plane cones are relaxed (numerical).
Candidate generator sets are re-checked with the exact SOC test."""
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy import sparse
from fl_common import *


def sphere_dirs(k):
    # quasi-uniform directions on S^2 (Fibonacci) plus axes
    pts = [np.array(v, float) for v in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]]
    ga = np.pi * (3 - np.sqrt(5))
    for i in range(k):
        z = 1 - 2 * (i + 0.5) / k
        r = np.sqrt(1 - z * z)
        pts.append(np.array([r * np.cos(ga * i), r * np.sin(ga * i), z]))
    return pts


class MilpPricer:
    def __init__(self, S, G, ndirs=40):
        self.S = S
        G = np.asarray(G, dtype=complex)
        self.G = 3 * G / np.trace(G).real          # trace 3
        self.gvec = herm_vec(self.G)
        Ginv = np.linalg.inv(self.G)
        self.Ml = np.array([1.0 / np.real(np.vdot(v, Ginv @ v)) for v in S.lines]) * 1.0001
        self.dirs = sphere_dirs(ndirs)
        self.extra_cuts = []        # (plane p, n) tangent cuts added later
        self.nogoods = []           # generator sets (bitmask) known infeasible

    def solve(self, mu, time_limit=60, words=None):
        S = self.S
        if words is None:
            words = [int(w) for w in np.nonzero(mu > 1e-9)[0]]
        n = len(words)
        nl, npl = S.nl, len(S.planes)
        ng = S.ng
        # variable layout: y (ng) | z (n) | c (nl) | plane (4*npl)
        oy, oz, oc, op = 0, ng, ng + n, ng + n + nl
        nv = op + 4 * npl
        rows, lo, hi = [], [], []
        data_r, data_c, data_v = [], [], []
        r = 0
        def addrow(cols, vals, l, h):
            nonlocal r
            for c_, v_ in zip(cols, vals):
                data_r.append(r); data_c.append(c_); data_v.append(v_)
            lo.append(l); hi.append(h); r += 1
        # z_w + y_g <= 1 for g not eligible
        for q, w in enumerate(words):
            e = S.elig_word[w]
            for g in range(ng):
                if not (e >> g) & 1:
                    addrow([oz + q, oy + g], [1, 1], -np.inf, 1)
        # c_l <= M_l y_l
        for l in range(nl):
            addrow([oc + l, oy + l], [1, -self.Ml[l]], -np.inf, 0)
        # plane trace <= 3 y_p ; outer approx  n1(a-d) + n2(2b) + n3(2c) <= a + d
        for p in range(npl):
            a, d, b, c = op + 4 * p, op + 4 * p + 1, op + 4 * p + 2, op + 4 * p + 3
            addrow([a, d, oy + nl + p], [1, 1, -3.0001], -np.inf, 0)
            for nn in self.dirs:
                addrow([a, d, b, c], [nn[0] - 1, -nn[0] - 1, 2 * nn[1], 2 * nn[2]], -np.inf, 0)
        for p, nn in self.extra_cuts:
            a, d, b, c = op + 4 * p, op + 4 * p + 1, op + 4 * p + 2, op + 4 * p + 3
            addrow([a, d, b, c], [nn[0] - 1, -nn[0] - 1, 2 * nn[1], 2 * nn[2]], -np.inf, 0)
        # equality G = sum
        for k in range(9):
            cols, vals = [], []
            for l in range(nl):
                if abs(S.line_vec[l][k]) > 1e-14:
                    cols.append(oc + l); vals.append(S.line_vec[l][k])
            for p in range(npl):
                for j in range(4):
                    if abs(S.plane_blocks[p][k, j]) > 1e-14:
                        cols.append(op + 4 * p + j); vals.append(S.plane_blocks[p][k, j])
            addrow(cols, vals, self.gvec[k], self.gvec[k])
        # no-goods: sum_{g in E} y_g <= |E| - 1  is wrong direction; an infeasible E means
        # the chosen set must not be a SUBSET of E: sum_{g notin E} y_g >= 1
        for E in self.nogoods:
            cols = [oy + g for g in range(ng) if not (E >> g) & 1]
            addrow(cols, [1] * len(cols), 1, np.inf)
        A = sparse.csr_matrix((data_v, (data_r, data_c)), shape=(r, nv))
        cobj = np.zeros(nv)
        cobj[oz:oz + n] = -np.array([mu[w] for w in words])
        lb = np.zeros(nv); ub = np.full(nv, np.inf)
        ub[oy:oy + ng] = 1; ub[oz:oz + n] = 1
        lb[op:] = -np.inf
        for p in range(npl):
            lb[op + 4 * p] = 0; lb[op + 4 * p + 1] = 0
        integ = np.zeros(nv); integ[oy:oy + ng] = 1
        res = milp(cobj, constraints=LinearConstraint(A, lo, hi), integrality=integ, bounds=Bounds(lb, ub),
                   options={'time_limit': time_limit, 'disp': False, 'mip_rel_gap': 1e-6})
        out = {'status': res.status, 'message': res.message}
        if res.x is None:
            out['U'] = float('inf'); out['E'] = None
            return out
        out['val'] = -res.fun
        db = getattr(res, 'mip_dual_bound', None)
        out['U'] = -db if db is not None else float('inf')
        y = res.x[oy:oy + ng]
        E = 0
        for g in range(ng):
            if y[g] > 0.5:
                E |= 1 << g
        out['E'] = E
        out['planes'] = {p: res.x[op + 4 * p: op + 4 * p + 4] for p in range(npl) if y[nl + p] > 0.5}
        return out

    def add_tangent(self, p, x):
        a, d, b, c = x
        v = np.array([a - d, 2 * b, 2 * c])
        nv = np.linalg.norm(v)
        if nv > 1e-12:
            self.extra_cuts.append((p, v / nv))


def exact_price(S, mu, G, fc=None, time_limit=60, max_rounds=30, ndirs=40, verbose=False):
    """Returns (U, best_weight, bestE): U valid upper bound (relaxation dual bound,
    tightened by cuts); bestE an exactly-feasible generator set with weight best_weight."""
    pr = MilpPricer(S, G, ndirs)
    fc = fc or FastCone(S, 3 * np.asarray(G) / np.trace(G).real)
    best_w, best_E = 0.0, None
    U = float('inf')
    for rnd in range(max_rounds):
        out = pr.solve(mu, time_limit=time_limit)
        U = out['U']
        E = out['E']
        if E is None:
            break
        T = S.closure(E)
        wT = float(mu[bits_to_bool(T)].sum())
        if fc.feasible(E):
            if wT > best_w:
                best_w, best_E = wT, E
            if verbose:
                print('round', rnd, 'U %.6f' % U, 'feasible E weight %.6f' % wT)
            break
        # infeasible: add tangent cuts for violated planes, and a no-good
        for p, x in out['planes'].items():
            pr.add_tangent(p, x)
        pr.nogoods.append(E)
        if verbose:
            print('round', rnd, 'U %.6f' % U, 'candidate infeasible (weight %.6f), cuts added' % wT)
    return U, best_w, best_E, pr
