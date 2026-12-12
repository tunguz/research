#!/usr/bin/env python3
"""Independent re-implementation (no import of the repo's search/ code) of the
'conservative projective LP' of a gauss2 five-basis configuration at G = I,
following the case split documented in search/evaluator.py (candidate_masks,
include_free=True), but with EXACT Gaussian-integer arithmetic for every
orthogonality / parallelism test:
  special lines S = distinct perp(a, b) over pairs of non-parallel Alice rays
  (ii)  S_i _|_ S_j:   hit(S_i) & hit(S_j) & hit(perp(S_i, S_j))
  (iii) S_i, ray a not parallel to S_i: v2 = perp(S_i, a), v3 = perp(S_i, v2):
        hit(S_i) & hit(v2) & hit(v3)
  (iv)  Alice ray r:   contains(r) & hit(r)
  (v)   conservative: three distinct Alice rays a1,a2,a3:
        contains(a1) & contains(a2) & contains(a3)
  hit(v) = words containing an Alice ray orthogonal to v; contains(r) = words
  containing the ray r.  perp(a, b) = conj(a x b).
LP: min sum x_m s.t. every word covered >= 1, x >= 0.
Solved with (1) CVXPY + Clarabel (interior point; independent solver) and
(2) scipy HiGHS dual simplex, whose vertex primal/dual are rationalised and
checked EXACTLY (Fractions): a feasible primal and a feasible dual with equal
value prove the LP value exactly (for this mask family).
Also reports 'big' = largest mask among kinds (ii)-(iv) (repo prefilter).
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as F

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import glib
from glib import ip, same_ray, gconj, gmul, gadd


def neg(z):
    return (-z[0], -z[1])


def perp(a, b):
    c = [gadd(gmul(a[1], b[2]), neg(gmul(a[2], b[1]))),
         gadd(gmul(a[2], b[0]), neg(gmul(a[0], b[2]))),
         gadd(gmul(a[0], b[1]), neg(gmul(a[1], b[0])))]
    c = tuple(gconj(x) for x in c)
    if all(x == (0, 0) for x in c):
        return None
    return c


def orth(a, b):
    return ip(a, b) == (0, 0)


def masks_of(idx):
    alice = [[glib.RAYS[i] for i in glib.BASES[b]] for b in idx]
    m = len(alice)
    rays = [v for B in alice for v in B]
    slot = [(x, o) for x in range(m) for o in range(3)]
    words = list(itertools.product(range(3), repeat=m))
    fix = [[sum(1 << i for i, w in enumerate(words) if w[x] == o) for o in range(3)] for x in range(m)]

    def hit(v):
        h = 0
        for s, a in enumerate(rays):
            if orth(a, v):
                x, o = slot[s]
                h |= fix[x][o]
        return h

    def contains(r):
        h = 0
        for s, a in enumerate(rays):
            if same_ray(a, r):
                x, o = slot[s]
                h |= fix[x][o]
        return h

    S = []
    for a, b in itertools.combinations(rays, 2):
        if same_ray(a, b):
            continue
        c = perp(a, b)
        if not any(same_ray(c, t) for t in S):
            S.append(c)
    hits = [hit(s) for s in S]
    masks = {}

    def add(mk, kind):
        if mk and mk not in masks:
            masks[mk] = kind

    n = len(S)
    for i in range(n):
        for j in range(i + 1, n):
            if orth(S[i], S[j]):
                t = perp(S[i], S[j])
                add(hits[i] & hits[j] & hit(t), 'ii')
    for i in range(n):
        r = S[i]
        for a in rays:
            if same_ray(a, r):
                continue
            v2 = perp(r, a)
            v3 = perp(r, v2)
            add(hits[i] & hit(v2) & hit(v3), 'iii')
    for r in rays:
        add(contains(r) & hit(r), 'iv')
    distinct = []
    for a in rays:
        if not any(same_ray(a, b) for b in distinct):
            distinct.append(a)
    cont = [contains(a) for a in distinct]
    for i, j, k in itertools.combinations(range(len(distinct)), 3):
        add(cont[i] & cont[j] & cont[k], 'v')
    big = max((bin(mk).count('1') for mk, kd in masks.items() if kd != 'v'), default=0)
    return masks, len(words), big, len(S)


def maximal(masks):
    ms = sorted(set(masks), key=lambda x: -bin(x).count('1'))
    out = []
    for mk in ms:
        if not any((mk & o) == mk for o in out):
            out.append(mk)
    return out


def lp_solve(ms, nw, exact=False):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    n = len(ms)
    A = np.zeros((nw, n))
    for j, mk in enumerate(ms):
        for i in range(nw):
            if (mk >> i) & 1:
                A[i, j] = 1.0
    if (A.sum(axis=1) == 0).any():
        return {'lp_highs': float('inf'), 'lp_clarabel': float('inf')}
    res = linprog(np.ones(n), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, None), method='highs-ds')
    out = {'lp_highs': float(res.fun)}
    import cvxpy as cp
    x = cp.Variable(n)
    pr = cp.Problem(cp.Minimize(cp.sum(x)), [A @ x >= 1, x >= 0])
    pr.solve(solver=cp.CLARABEL)
    out['lp_clarabel'] = float(pr.value)
    if exact:
        xr = [F(float(v)).limit_denominator(1000) for v in res.x]
        y = -res.ineqlin.marginals
        yr = [F(float(v)).limit_denominator(1000) for v in y]
        xr = [max(v, F(0)) for v in xr]
        yr = [max(v, F(0)) for v in yr]
        prim_ok = all(sum(xr[j] for j in range(n) if (ms[j] >> i) & 1) >= 1 for i in range(nw))
        colsum = [sum(yr[i] for i in range(nw) if (ms[j] >> i) & 1) for j in range(n)]
        mx = max(colsum)
        dual_ok = mx <= 1
        out.update({'exact_primal_feasible': prim_ok, 'exact_primal_value': str(sum(xr)),
                    'exact_dual_feasible': dual_ok, 'exact_dual_value': str(sum(yr)),
                    'exact_dual_value_scaled': str(sum(yr) / mx) if mx > 0 else None,
                    'exact_lp_equal': prim_ok and dual_ok and sum(xr) == sum(yr),
                    'n_maximal_masks': n})
    return out


def evaluate(idx, exact=False):
    t = time.time()
    masks, nw, big, nS = masks_of(idx)
    ms = maximal(list(masks))
    r = {'idx': list(idx), 'n_masks': len(masks), 'n_special': nS, 'big': big, 'prefiltered': 8 * big < nw}
    r.update(lp_solve(ms, nw, exact=exact))
    r['time'] = time.time() - t
    return r


if __name__ == '__main__':
    import warnings
    warnings.filterwarnings('ignore')
    SIX = [[1, 9, 23, 37, 39], [1, 39, 45, 63, 68], [3, 9, 17, 19, 23],
           [3, 9, 17, 19, 24], [3, 15, 35, 38, 62], [3, 15, 36, 37, 62]]
    res = []
    for idx in SIX:
        r = evaluate(idx, exact=True)
        print(json.dumps(r), flush=True)
        res.append(r)
    json.dump(res, open(os.path.join(HERE, 'lp_six_out.json'), 'w'), indent=1)
