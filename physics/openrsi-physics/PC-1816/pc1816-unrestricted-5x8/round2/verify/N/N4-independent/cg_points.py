#!/usr/bin/env python3
"""Verifier N4 (numerical, sampled -- NOT a robust bound): fractional POVM cover with
ROUND ONE's column generation (search/povm_check.column_generation) at G = I and at
points of W found with MY W formulation (support maximisers in Gell-Mann directions,
pulled 10% toward I/3 so they lie inside W by convexity).
Usage: python -B cg_points.py LIB idx OUT.json gm_index:sign [gm_index:sign ...]"""
import json
import os
import sys
import time
import warnings

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
warnings.filterwarnings('ignore')
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from wshape import build, gellmann  # noqa: E402
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS  # noqa: E402
import povm_check as PC  # noqa: E402

if __name__ == '__main__':
    lib, sidx, out = sys.argv[1:4]
    dirs = [(int(s.split(':')[0]), int(s.split(':')[1])) for s in sys.argv[4:]]
    idx = [int(s) for s in sidx.split(',')]
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    G, cons, nw = build(lib, idx)
    GM = gellmann()
    res = {'lib': lib, 'idx': idx, 'points': []}
    pts = [('I', np.eye(3) / 3)]
    for k, s in dirs:
        prob = cp.Problem(cp.Maximize(s * cp.real(cp.trace(GM[k] @ G))), cons)
        prob.solve(solver=cp.CLARABEL)
        Gx = 0.9 * G.value + 0.1 * np.eye(3) / 3
        Gx = (Gx + Gx.conj().T) / 2
        pts.append(('gm%d:%+d (support %.4f), 0.9*ext+0.1*I/3' % (k, s, prob.value), Gx))
    for name, Gp in pts:
        t = time.time()
        try:
            val, done = PC.column_generation(alice, G=Gp, verbose=False, node_limit=2_000_000)
            rec = {'point': name, 'eig': [float(e) for e in np.linalg.eigvalsh(Gp)],
                   'cg_value': float(val), 'complete': bool(done), 'time': round(time.time() - t, 1)}
        except Exception as ex:
            rec = {'point': name, 'error': str(ex), 'time': round(time.time() - t, 1)}
        res['points'].append(rec)
        print(json.dumps(rec), flush=True)
        json.dump(res, open(out, 'w'), indent=1)
