#!/usr/bin/env python3
"""Probe the off-diagonal extent of W for the two orbits whose off-diagonal
supports are tiny and solver-dependent (track ~1e-4, independent dual ~1e-3,
'optimal_inaccurate'): primal maximisation of Tr(lambda G) with numpy-verified
decompositions, and feasibility of I/3 + s*(G*-I/3) at s = 0.5.  Label: numerical."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import json, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_w as IW
import primal_ext as PE
import cvxpy as cp
I3 = np.eye(3, dtype=complex) / 3
out = {}
for nm in sys.argv[1:]:
    F = IW.Fam(nm)
    prob, cpar, g, y = PE.build_primal(F)
    rec = {}
    for lab, L in IW.gellmann()[:6]:
        cpar.value = IW.inner(L)
        prob.solve(solver=cp.CLARABEL)
        G = IW.h2H(np.asarray(g.value)); G = (G + G.conj().T) / 2
        res, blk = PE.verify(F, G, y.value)
        val = float(np.trace(L @ G).real)
        mem = F.member(I3 + 0.5 * (G - I3))
        rec[lab] = {'status': prob.status, 'value': val, 'max_residual': res, 'min_block_eig': blk,
                    'half_point': {k: mem.get(k) for k in ('status', 'max_residual', 'min_block_eig')}}
        print(nm, lab, rec[lab], flush=True)
    out[nm] = rec
json.dump(out, open(os.path.join(HERE, 'data', 'thin_probe.json'), 'w'), indent=1)
