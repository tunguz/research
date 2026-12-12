#!/usr/bin/env python3
"""Self-tests for mlm.py: Jacobian vs finite differences; realizable toy graphs reach ~0 inside."""
import json, sys, time
import numpy as np
from mlm import Core, multistart, haar
from recount import compress

rng = np.random.default_rng(5)
st = json.load(open(sys.argv[1]))
C = st['cores'][12]
ce, P = compress(C)
core = Core(ce, P)
U = np.array([haar(rng) for _ in range(P)]); p, w = 0.3, 0.4
R, J = core.rj(U, p, w)
h = 1e-7
Jn = np.zeros_like(J)
for k in range(core.n):
    d = np.zeros(core.n); d[k] = h
    if k < 6 * P:
        Rp = core.rj(core.retract(U, d[:6*P]), p, w)[0]; Rm = core.rj(core.retract(U, -d[:6*P]), p, w)[0]
    elif k == 6 * P:
        Rp = core.rj(U, p + h, w)[0]; Rm = core.rj(U, p - h, w)[0]
    else:
        Rp = core.rj(U, p, w + h)[0]; Rm = core.rj(U, p, w - h)[0]
    Jn[:, k] = (Rp - Rm) / (2 * h)
print('jacobian max abs err', np.abs(J - Jn).max())
# toy realizable graphs: a path and a single edge on 2 settings -> must reach ~0 strictly inside
for name, edges, PP in [('one edge', [((0, 0), (1, 0))], 2),
                        ('path', [((0, 0), (1, 0)), ((1, 1), (2, 0)), ((2, 1), (0, 1))], 3)]:
    r = multistart(edges, PP, 1, budget_s=3, max_starts=4)
    print(name, r['best_f'], r['info'], r['realized_inside'])
t = time.time()
r = multistart(ce, P, 11, budget_s=10, max_starts=12)
print('core 12', r['best_f'], r['info'], r['n_starts'], r['start_costs_q'], round(time.time() - t, 1), 's; reported',
      st['core_info'][12]['residual2'], st['core_info'][12]['active'])
