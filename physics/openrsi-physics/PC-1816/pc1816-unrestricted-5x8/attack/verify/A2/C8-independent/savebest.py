#!/usr/bin/env python3
"""Re-run the fixed-state starts of results/fixed_core100_s2_0.966383.json at s3 = 1/26 (same seeds,
same settings) and save the best point, with per-edge residuals, so the value can be re-checked.
Usage: savebest.py <core> <s2> <s3> <seed0> <nstarts> <maxit> <out.json>"""
import json
import sys

import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent')
from c8lm import load_core, Model, haar, lm  # noqa: E402

core, s2, s3, seed0, n, maxit, out = (int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]),
                                     int(sys.argv[5]), int(sys.argv[6]), sys.argv[7])
edges, P = load_core(core)
mo = Model(edges, P)
best = None
for k in range(n):
    rng = np.random.default_rng(seed0 + k)
    U0 = np.array([haar(rng) for _ in range(P)])
    c, U, _, _, _, nit = lm(mo, U0, s3, 0.0, fix_state=True, maxit=maxit, s2fixed=s2)
    if best is None or c < best[0]:
        best = (c, U, seed0 + k)
c, U, sd = best
r = mo.resid(U, s2, s3)
orth = max(float(np.max(np.abs(U[x].conj().T @ U[x] - np.eye(3)))) for x in range(P))
json.dump({'core': core, 'state_amplitudes_s1_1': [1.0, s2, s3], 'triangle_slack': s2 + s3 - 1.0,
           's3_times_2m': s3 * 26, 'best_seed': sd, 'cost': c, 'edge_residual_abs': np.abs(r).tolist(),
           'max_orthonormality_defect': orth, 'U_re': U.real.tolist(), 'U_im': U.imag.tolist(),
           'edges': [[list(a), list(b)] for a, b in edges]}, open(out, 'w'), indent=1)
print(core, s2, s3, 'best seed', sd, 'cost', c, 'orth defect', orth)
