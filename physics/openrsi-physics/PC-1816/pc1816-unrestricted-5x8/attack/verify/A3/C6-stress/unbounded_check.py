#!/usr/bin/env python3
"""C6: are any of the 70 cores NOT realized in the real3 box realizable without the box?
From each core's best real3 point (repro_outside.json), run LM on the pure core residual with
log g2, log g3 unbounded (analyze_cont.Cont parametrization), plus 6 fresh random starts each.
Realized = squared residual < 1e-20.  Reports state (slack, s1/s3) of any realization."""
import json, os, sys, time
import numpy as np
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from analyze_cont import Cont, R3
rows = [r for r in json.load(open('repro_outside.json'))['rows'] if not r['realized']]
out = []
t0 = time.time()
for r in rows:
    P, edges = r['P'], [tuple(map(tuple, e)) for e in r['edges']]
    pb = Cont(P, edges)
    f = lambda zz: pb.pad(pb.core_res(zz))
    starts = [pb.z_from_real3(r['z'])]
    rng = np.random.default_rng(700_000 + r['core'])
    for _ in range(6):
        z0 = R3.Problem(P, edges).start(rng)
        zz = pb.z_from_real3(z0)
        zz[-2:] = rng.normal(scale=3.0, size=2)
        starts.append(zz)
    best = (np.inf, None)
    for z0 in starts:
        try:
            res = least_squares(f, z0, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000)
        except Exception:
            continue
        c = float(np.sum(pb.core_res(res.x) ** 2))
        if c < best[0]:
            best = (c, res.x)
    c, z = best
    _, g = pb.split(z)
    s, sl, ra = pb.state(g)
    row = {'core': r['core'], 'real3_box_best': r['residual2'], 'unbounded_best': c, 'realized': c < 1e-20,
           'amplitudes': s.tolist(), 'slack': float(sl), 's1/s3': float(ra)}
    out.append(row)
    print(json.dumps(row), flush=True)
res = {'tested': len(out), 'realized_unbounded': [x['core'] for x in out if x['realized']],
       'realized_inside_region': [x['core'] for x in out if x['realized'] and x['slack'] > 1e-8 and x['s1/s3'] <= 26],
       'time_s': time.time() - t0, 'rows': out}
json.dump(res, open('unbounded_check.json', 'w'), indent=1)
print({k: v for k, v in res.items() if k != 'rows'})
