#!/usr/bin/env python3
"""Negative controls: orbits the track classifies as W-empty must come out
infeasible in the independent primal model (G free, Tr G = 1) and give an
unbounded/infeasible dual support.  Label: numerical."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import json, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_w as IW
import primal_ext as PE
import cvxpy as cp
out = {}
for nm in sys.argv[1:]:
    t0 = time.time()
    F = IW.Fam(nm)
    prob, cpar, g, y = PE.build_primal(F)
    cpar.value = np.zeros(9)
    prob.solve(solver=cp.CLARABEL)
    F.build_dual()
    st, v, G = F.support(np.diag([1, -1, 0]).astype(complex))
    out[nm] = {'m': F.m, 'primal_status': prob.status, 'dual_support_status': st, 'time': round(time.time() - t0, 1)}
    print(nm, out[nm], flush=True)
json.dump(out, open(os.path.join(HERE, 'data', 'negctl.json'), 'w'), indent=1)
