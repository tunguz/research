#!/usr/bin/env python3
"""Core 342: points strictly inside the triangle condition with squared residual below the track's TOL.
Track thresholds (region_real.py): TOL = 1e-20 (squared residual), INTERIOR = 1e-8 (triangle slack).
State fixed at s3 = 1/26 (closed 2m edge), s2 = 25/26 + t (triangle slack t), unitaries optimized."""
import json, sys
import numpy as np
from mlm import Core
from recount import compress, relaxed_cost

st = json.load(open(sys.argv[1])); k = 342
ce, P = compress(st['cores'][k]); core = Core(ce, P, 13)
rng = np.random.default_rng(424242 + k)
for s in range(60):
    U, _, _ = core.random_start(rng)
    f, U, p, w, _ = core.solve(U, core.c, 0.0, iters=6000, stall=1500, fix_state=True)
    if f < 1e-20:
        break
rows = []
Uc = U.copy()
for t in (1.5e-8, 2e-8, 3e-8, 4e-8, 6e-8):
    s2 = 25 / 26 + t
    w = t / (1 - 25 / 26)
    f2, U2, p2, w2, _ = core.solve(Uc.copy(), core.c, w, iters=30000, stall=5000, fix_state=True)
    s2c, s3c = core.info(p2, w2)['s2'], core.info(p2, w2)['s3']
    V = np.concatenate([U2[x].T for x in range(P)], axis=0)
    g = np.array([1.0, s2c ** 2, s3c ** 2])
    rows.append({'t_target': t, 'triangle_slack': s2c + s3c - 1, 's2': s2c, 's3': s3c, 'f': f2,
                 'relaxed_cost_check': relaxed_cost(V, g, ce, P),
                 'max_unitarity_defect': float(max(np.abs(U2[x].conj().T @ U2[x] - np.eye(3)).max() for x in range(P))),
                 'passes_track_thresholds': bool(f2 < 1e-20 and s2c + s3c - 1 > 1e-8)})
    Uc = U2
json.dump(rows, open(sys.argv[2], 'w'), indent=1); print(json.dumps(rows, indent=1))
