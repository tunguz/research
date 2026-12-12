#!/usr/bin/env python3
"""Reproduce one TRF start of c8trf.py (same seed and settings) and save the final point.
Usage: save_trf_best.py <core> <seed> <nfev1> <nfev2> <perm_frac> <out.json>"""
import json
import sys

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent')
from c8trf import Soft, start, to_U  # noqa: E402
from c8lm import load_core, Model, S3MIN  # noqa: E402

core, seed, nfev1, nfev2, perm_frac, out = (int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]),
                                            float(sys.argv[5]), sys.argv[6])
edges, P = load_core(core)
so, mo = Soft(edges, P), Model(edges, P)
lb = np.full(so.n, -np.inf); ub = np.full(so.n, np.inf)
lb[-2], ub[-2], lb[-1], ub[-1] = S3MIN, 1.0, 0.0, 1.0
rng = np.random.default_rng(seed)
perm = rng.random() < perm_frac
z = start(rng, P, perm)
for nf in (nfev1, nfev2):
    z = least_squares(so.fun, z, jac=so.jac, bounds=(lb, ub), method='trf', x_scale='jac',
                      xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nf).x
V, s2, s3, _, _ = so.unpack(z)
U = to_U(z, P)
r = mo.resid(U, s2, s3)
rec = {'core': core, 'seed': seed, 'perm_start': bool(perm), 'state_amplitudes_s1_1': [1.0, float(s2), float(s3)],
       'triangle_slack': float(s2 + s3 - 1), 's3_minus_1/2m': float(s3 - S3MIN),
       'cost_exact_unitary_after_polar': mo.cost(U, s2, s3), 'cost_soft_track_definition': float(np.sum(so.fun(z) ** 2)),
       'edge_residual_abs': np.abs(r).tolist(), 'U_re': U.real.tolist(), 'U_im': U.imag.tolist(), 'z_soft': z.tolist()}
json.dump(rec, open(out, 'w'), indent=1)
print({k: rec[k] for k in ('core', 'seed', 'state_amplitudes_s1_1', 'triangle_slack', 'cost_exact_unitary_after_polar',
                           'cost_soft_track_definition')})
