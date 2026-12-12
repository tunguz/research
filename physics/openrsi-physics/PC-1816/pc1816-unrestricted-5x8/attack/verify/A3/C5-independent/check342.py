#!/usr/bin/env python3
"""Re-find a corner realization of core 342 and check it with the track-style evaluator; also test
whether it survives when the state is moved strictly inside the triangle condition (continuation)."""
import itertools, json, sys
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
s2, s3 = 25 / 26, 1 / 26
V = np.concatenate([U[x].T for x in range(P)], axis=0)
g = np.array([1.0, s2 ** 2, s3 ** 2])
out = {'start': s, 'f_exact_unitary': f, 'relaxed_cost': relaxed_cost(V, g, ce, P),
       'max_unitarity_defect': float(max(np.abs(U[x].conj().T @ U[x] - np.eye(3)).max() for x in range(P))),
       'max_edge_abs': float(max(abs(np.vdot(U[x][:, i], g * U[y][:, j])) for (x, i), (y, j) in ce))}
dmin = 2.0
for x, y in itertools.combinations(range(P), 2):
    for i in range(3):
        for j in range(3):
            dmin = min(dmin, 1 - abs(np.vdot(U[x][:, i], U[y][:, j])) ** 2)
out['min_ray_distance_across_settings'] = float(dmin)
# continuation strictly inside: triangle slack t, s3 = 1/26 kept (move s2 up), state fixed, unitaries re-optimized
cont = {}
for t in (1e-8, 1e-6, 1e-4, 1e-3, 1e-2):
    s2t = 25 / 26 + t
    w = (s2t - 25 / 26) / (1 - 25 / 26)
    f2, U2, _, _, _ = core.solve(U.copy(), core.c, w, iters=20000, stall=3000, fix_state=True)
    cont[str(t)] = f2
out['fixed_state_inside_continuation_f'] = cont
json.dump(out, open(sys.argv[2], 'w'), indent=1); print(json.dumps(out, indent=1))
