#!/usr/bin/env python3
"""Positive / scaling controls for the fixed-state LM used in c6_stress.py.
(1) core 18 with its last edge (2,2)-(3,1) removed is realizable for every G: residual must be ~0.
(2) core 18 itself at s = (1, 1, s3) for several s3: least residual vs F = g3^3(2+g3)/(1+g3)^2 and 2 g3^3.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import c6_stress as S  # noqa: E402

core18 = [((0, 1), (1, 0)), ((0, 1), (1, 1)), ((0, 1), (2, 0)), ((0, 1), (2, 2)), ((1, 2), (2, 1))]
out = {}
pb = S.RR.Problem(3, core18[:4], 15, 'closed')
best = min(S.fixed_solve(3, core18[:4], [1.0, (29 / 30) ** 2, 1 / 900],
                         pb.start(np.random.default_rng(s), t=np.zeros(2))[:6 * pb.nvec], 2500)[0] for s in range(4))
out['positive_control_core18_minus_last_edge'] = best
print('positive control (core 18 minus last edge) min residual^2:', best)
pb = S.RR.Problem(3, core18, 15, 'closed')
for s3 in (1 / 15, 1 / 30, 1 / 60, 1 / 120):
    g3 = s3 * s3
    c = min(S.fixed_solve(3, core18, [1.0, 1.0, g3], pb.start(np.random.default_rng(s), t=np.zeros(2))[:6 * pb.nvec],
                          4000)[0] for s in range(6))
    F = g3 ** 3 * (2 + g3) / (1 + g3) ** 2
    out[f's3={s3:.6f}'] = {'lm_min': c, 'F': F, '2g3^3': 2 * g3 ** 3, 'lm/F': c / F, 'lm/2g3^3': c / (2 * g3 ** 3)}
    print(f's3={s3:.6f}: LM {c:.10e}  F {F:.10e}  LM/F {c/F:.8f}  LM/2g3^3 {c/(2*g3**3):.6f}', flush=True)
json.dump(out, open(os.path.join(HERE, 'results', 'controls.json'), 'w'), indent=1)
