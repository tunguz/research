#!/usr/bin/env python3
"""Is Clarabel's support function of W accurate to better than the 1e-7 box slack used by
robust_cg.py?  Re-solve the 16 support SOCPs of the real analogue and Cabello with tighter
tolerances and more iterations; compare with classify.jsonl and with SCS.  NUMERICAL."""
import json
import os
import sys
TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TRACK)
import core  # noqa: E402
recs = {}
for l in open(os.path.join(TRACK, 'results', 'classify.jsonl')):
    if '"idx": [0, 22, 23, 24, 25]' in l or '"idx": [0, 10, 13, 18, 21]' in l:
        r = json.loads(l)
        recs[(r['lib'], tuple(r['idx']))] = r
scs = {}
for l in open(os.path.join(OUT, 'results', 'scs_rerun.jsonl')):
    r = json.loads(l)
    scs[(r['lib'], tuple(r['idx']))] = r.get('scs_supports')
out = {}
for key in (('real2', (0, 22, 23, 24, 25)), ('e57', (0, 10, 13, 18, 21))):
    r = recs[key]
    geo = core.Geo(core.alice_from(key[0], list(key[1])))
    tight, st = [], []
    for D in core.gellmann():
        for sg in (1, -1):
            s = core.solve_W(geo, objective='support', D=sg * D, tol=1e-12, max_iter=1000)
            tight.append(s.get('value')); st.append(s['status'])
    cl = r['supports']
    sc = scs[key]
    out['%s_%s' % key] = {'clarabel_classify': cl, 'clarabel_tight': tight, 'status_tight': sorted(set(st)), 'scs': sc,
                          'max_tight_minus_classify': max(t - c for t, c in zip(tight, cl)),
                          'max_scs_minus_tight': max(s - t for s, t in zip(sc, tight)),
                          'argmax_scs_minus_classify': max(range(16), key=lambda i: sc[i] - cl[i])}
    print(key, {k: v for k, v in out['%s_%s' % key].items() if k not in ('clarabel_classify', 'clarabel_tight', 'scs')}, flush=True)
json.dump(out, open(os.path.join(OUT, 'results', 'support_precision.json'), 'w'), indent=1)
