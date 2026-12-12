#!/usr/bin/env python3
"""Support functions of W_S for S = the 18 'hard' words (I on the boundary of
K(w)); W is contained in W_S.  NUMERICAL (CVXPY + Clarabel, and SCS).
Usage: w_hard.py out.json"""
import json, os, sys, warnings
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
warnings.filterwarnings('ignore')
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import geom
from milp_price import plane_basis
from w_check import build, gellmann
C = geom.Config([10, 11, 12, 14, 16, 19])
U = {C.slot[s]: plane_basis(C.rayf[s]) for s in range(len(C.rays))}
hard = [tuple(json.loads(k.replace('(', '[').replace(')', ']'))) for k in json.load(open(os.path.join(HERE, 'hard_words_exact.json')))['words']]
S = [C.words.index(w) for w in hard]
prob, Xp, G = build(C, S, U)
rng = np.random.default_rng(1)
dirs = []
for L in gellmann():
    dirs += [L, -L]
for k in range(12):
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)); A = A + A.conj().T
    A = A - np.trace(A).real / 3 * np.eye(3); dirs.append(A / np.linalg.norm(A))
out = {'n_words': len(S), 'label': 'numerical'}
for solver in ('CLARABEL', 'SCS'):
    vals = []
    for X in dirs:
        Xp.value = X
        if solver == 'SCS':
            prob.solve(solver='SCS', eps=1e-10, max_iters=500000)
        else:
            prob.solve(solver='CLARABEL')
        vals.append(float(prob.value))
    out[solver] = {'supports': vals, 'max_abs': float(max(abs(v) for v in vals))}
    print(solver, out[solver]['max_abs'], flush=True)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
