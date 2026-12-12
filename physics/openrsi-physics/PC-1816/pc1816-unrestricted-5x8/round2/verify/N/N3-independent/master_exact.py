#!/usr/bin/env python3
"""EXACT optimal vertex of the master LP over the track's 495 columns
(verifier N3): HiGHS dual-simplex vertex -> support S and tight rows R ->
exact rational solve A[R,S] x_S = 1 -> check x >= 0, A x >= 1, sum x.
Usage: master_exact.py in.json out.json"""
import json, os, sys
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from primal_check import solve_exact
d = json.load(open(sys.argv[1]))
cols = [int(h, 16) for h in d['final_columns_hex']]
nw = 729
A = np.zeros((nw, len(cols)))
for j, m in enumerate(cols):
    for i in range(nw):
        if (m >> i) & 1: A[i, j] = 1
lp = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(nw), bounds=[(0, None)] * len(cols), method='highs-ds')
S = [j for j in range(len(cols)) if lp.x[j] > 1e-9]
cov = A @ lp.x
R = [i for i in range(nw) if abs(cov[i] - 1) < 1e-9]
M = [[Fr(int(A[i, j])) for j in S] for i in R]
x = solve_exact(M, [Fr(1)] * len(R))
out = {'lp_float': float(lp.fun), 'support': len(S), 'tight_rows': len(R)}
if x is not None:
    X = [Fr(0)] * len(cols)
    for q, j in enumerate(S): X[j] = x[q]
    nonneg = all(v >= 0 for v in X)
    covered = all(sum(X[j] for j in range(len(cols)) if (cols[j] >> i) & 1) >= 1 for i in range(nw))
    out.update({'exact_nonneg': nonneg, 'exact_cover': covered, 'exact_sum': str(sum(X)),
                'x': [[j, str(X[j])] for j in S]})
out['label'] = 'exact'
json.dump(out, open(sys.argv[2], 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'x'}))
