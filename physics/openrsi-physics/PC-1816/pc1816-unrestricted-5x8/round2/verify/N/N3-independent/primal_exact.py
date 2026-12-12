#!/usr/bin/env python3
"""EXACT primal certificate (verifier N3): fractional cover at G = I is <= 43.5.
(1) every one of the track's 495 columns is excludable at I, by an exact
    decomposition I = sum_k c_k u_k u_k^dag (c_k >= 0 rational, u_k exact in
    Z[w]^3) where each u_k either is a line orthogonal to a ray of every word
    of T, or lies in a^perp for a ray a common to all words of T;
(2) the master LP solution (HiGHS) is rounded to rationals and checked exactly:
    x >= 0, every word covered with total weight >= 1, sum x = 43.5.
Usage: primal_exact.py in.json out.json"""
import itertools, json, os, sys
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import geom
from geom import perp, is_zero_vec, ROOT6, ZERO, herm, iszero, same_line
from primal_check import exact_rows, solve_exact

C = geom.Config([10, 11, 12, 14, 16, 19])
d = json.load(open(sys.argv[1]))
cols = [int(h, 16) for h in d['final_columns_hex']]
vals = [ZERO] + ROOT6 + [(Fr(2), Fr(0)), (Fr(-2), Fr(0))] + [geom.add(ROOT6[i], ROOT6[j]) for i in range(6) for j in range(i + 1, 6)]
aux = [tuple(vals[k] for k in t) for t in itertools.product(range(len(vals)), repeat=3)]
aux = [v for v in aux if not is_zero_vec(v)]
bI = [Fr(1)] * 3 + [Fr(0)] * 6

def key(v):
    f = geom.normf(v); k = np.argmax(np.abs(f) > 1e-9); f = f * abs(f[k]) / f[k]
    return tuple(np.round(np.r_[f.real, f.imag], 8))

def exact_col(T):
    words = [C.words[i] for i in T]
    cands, keys = [], set()
    for g, v in enumerate(C.lines):
        if all(any(w[x] in C.inc[g][x] for x in range(6)) for w in words):
            k = key(v)
            if k not in keys:
                keys.add(k); cands.append(v)
    common = [x for x in range(6) if len(set(w[x] for w in words)) == 1]
    for x in common:
        a = C.alice[x][words[0][x]]
        for e in aux:
            v = perp(a, e)
            if is_zero_vec(v): continue
            k = key(v)
            if k not in keys:
                keys.add(k); cands.append(v)
    rows = [exact_rows(v) for v in cands]
    A = np.array([[float(q) for q in r] for r in rows]).T
    lp = linprog(np.zeros(len(cands)), A_eq=A, b_eq=[float(q) for q in bI], bounds=[(0, None)] * len(cands), method='highs-ds')
    if lp.status != 0:
        return False, len(cands)
    supp = [q for q in range(len(cands)) if lp.x[q] > 1e-10]
    xs = solve_exact([[rows[q][k] for q in supp] for k in range(9)], bI)
    if xs is None or any(x < 0 for x in xs):
        return False, len(cands)
    # exact re-verification of membership of every used vector
    for q in supp:
        u = cands[q]
        hits_all = all(any(iszero(herm(C.alice[x][w[x]], u)) for x in range(6)) for w in words)
        in_common_perp = any(iszero(herm(C.alice[x][words[0][x]], u)) for x in common)
        if not (hits_all or in_common_perp):
            return False, len(cands)
    S = [sum(xs[i] * rows[supp[i]][k] for i in range(len(supp))) for k in range(9)]
    return S == bI, len(cands)

res = []
for ci, mask in enumerate(cols):
    T = [i for i in range(C.nw) if (mask >> i) & 1]
    ok, nc = exact_col(T)
    res.append(ok)
nexact = sum(res)
# master LP, exact rounding
A = np.zeros((C.nw, len(cols)))
for j, mask in enumerate(cols):
    for i in range(C.nw):
        if (mask >> i) & 1: A[i, j] = 1
lp = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(C.nw), bounds=[(0, None)] * len(cols), method='highs-ds')
xr = [Fr(round(x * 2), 2) for x in lp.x]   # try half-integral rounding
cover_ok = all(sum(xr[j] for j in range(len(cols)) if (cols[j] >> i) & 1) >= 1 for i in range(C.nw))
out = {'ncols': len(cols), 'n_cols_exactly_feasible': nexact, 'all_cols_exact': nexact == len(cols),
       'lp_value_float': float(lp.fun), 'rounded_x_half_integral': True, 'rounded_cover_valid': bool(cover_ok),
       'rounded_sum': str(sum(xr)), 'n_positive_x': sum(1 for x in xr if x > 0),
       'x_support': [[j, str(xr[j])] for j in range(len(cols)) if xr[j] > 0],
       'failed_cols': [j for j in range(len(cols)) if not res[j]], 'label': 'exact'}
json.dump(out, open(sys.argv[2], 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'x_support'}))
