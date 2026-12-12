#!/usr/bin/env python3
"""e57 [1,4,11,12,16,17]: W (own model) is the segment G(g) = diag(g,(1-g)/2,(1-g)/2).
Check the transverse support (G11 - G22), then run own column generation (all 729 words)
at points along the segment.  NUMERICAL."""
import os, json, time, sys
import numpy as np
from mylib import Cfg, PointOracle, DistOracle, column_generation
from wmodel import WModel

HERE = os.path.dirname(os.path.abspath(__file__))
secs = float(sys.argv[1]) if len(sys.argv) > 1 else 40
c = Cfg('e57', [1, 4, 11, 12, 16, 17])
wm = WModel(c)
D = np.diag([0, 1, -1]).astype(complex)
out = {'lib': 'e57', 'idx': [1, 4, 11, 12, 16, 17], 'T': 7}
s1, v1, _ = wm.support(D)
s2, v2, _ = wm.support(-D)
s3, v3, Glo = wm.support(-np.diag([1, 0, 0]).astype(complex))   # min G00
s4, v4, Ghi = wm.support(np.diag([1, 0, 0]).astype(complex))    # max G00
out.update({'sup_G11_minus_G22': [v1, v2], 'G00_range': [-v3, v4], 'status': [s1, s2, s3, s4]})
print(out, flush=True)
glo, ghi = -v3, v4
gs = [glo, glo + 2e-5, glo + 0.25 * (ghi - glo), glo + 0.5 * (ghi - glo), glo + 0.75 * (ghi - glo), ghi - 2e-5, ghi]
res = []
for g in gs:
    G = np.diag([g, (1 - g) / 2, (1 - g) / 2]).astype(complex)
    o = DistOracle(c, G, tol=1e-6)
    r = column_generation(o, seconds=secs, price_seconds=secs)
    rec = {'g': g, 'status': r.get('status'), 'converged': r.get('converged'), 'lp_upper': r.get('lp_upper'),
           'best_lb': r.get('best_lb'), 'time': r.get('time'), 'iters': r.get('iters')}
    res.append(rec)
    print(rec, flush=True)
out['points'] = res
json.dump(out, open(os.path.join(HERE, 'scan_diag.json'), 'w'), indent=1, default=float)
