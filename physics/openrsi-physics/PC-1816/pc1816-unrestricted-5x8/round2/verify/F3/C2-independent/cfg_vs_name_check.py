#!/usr/bin/env python3
"""Float check that every configuration in the track's cfg files equals the
configuration rebuilt from its name (std + diag(z^e)F), basis by basis.
Run: python -B cfg_vs_name_check.py <cfg_mubF6.json> <cfg_mubF12_s3.json> <out.json>"""
import json, sys
import numpy as np
from float_margins_c2 import rays_from_name

res = {}
for f in sys.argv[1:3]:
    for c in json.load(open(f)):
        nb = rays_from_name(c['name'])
        cb = [np.array([[complex(*z) for z in v] for v in B]).T for B in c['alice']]
        def match(A, B):
            return all(any(abs(abs(np.vdot(A[:, i], B[:, j])) - 1) < 1e-9 for j in range(3)) for i in range(3))
        ok = len(nb) == len(cb) and all(sum(match(A, B) for B in nb) == 1 for A in cb)
        res[c['name']] = bool(ok)
print('configs', len(res), 'all match', all(res.values()), [k for k, v in res.items() if not v])
json.dump({'n': len(res), 'all_match': all(res.values()), 'per_cfg': res}, open(sys.argv[3], 'w'), indent=1)
