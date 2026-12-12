#!/usr/bin/env python3
"""C4-stress: core 113 (main-run core 342) at forced slack delta in (1e-8, 5e-8): does the least
residual drop below the track's TOL = 1e-20 while the slack exceeds its INTERIOR = 1e-8?"""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import indep_real as IR  # noqa
st = json.load(open(os.path.join(IR.TR, 'results/coincident_state.json')))
ce, P = IR.compress(st['cores'][113])
pb0 = IR.Prob(ce, P)
rng = np.random.default_rng(9)
zero = None
for t in range(200):
    c, x, inf = IR.lm(pb0, np.concatenate([rng.normal(size=18 * P), rng.uniform(0, np.pi, size=2)]), 4000)
    if c < 1e-20:
        zero = (c, x, inf); break
out = {'edge_zero': {'cost': zero[0], 'info': zero[2], 'after_starts': t + 1}, 'scan': []}
for delta in (5e-8, 3e-8, 2e-8, 1.5e-8, 1.2e-8):
    pbd = IR.Prob(ce, P, delta=delta)
    z = zero[1].copy()
    lo = max(zero[2]['s3'], 1 - zero[2]['s3'] + delta)
    z[18 * P], z[18 * P + 1] = pbd.params_from_state(min(1.0, lo + 1e-15), zero[2]['s3'])
    c1, x1, i1 = IR.lm(pbd, z, 20000)
    rec = {'delta': delta, 'cost': c1, 'slack': i1['triangle_slack'], 's2': i1['s2'], 's3': i1['s3'],
           'passes_track_criterion(cost<1e-20 and slack>1e-8)': bool(c1 < 1e-20 and i1['triangle_slack'] > 1e-8)}
    out['scan'].append(rec)
    print(json.dumps(rec), flush=True)
json.dump(out, open(os.path.join(HERE, 'threshold_113.json'), 'w'), indent=1, default=float)
