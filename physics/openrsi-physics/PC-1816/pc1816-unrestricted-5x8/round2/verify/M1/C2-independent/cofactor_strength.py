#!/usr/bin/env python3
"""Strength check of the probing rule families on B1's 76 algebraic certificates (all genuinely unrealizable):
closure only / closure+expansion / closure+expansion+cofactor, W = 4, depth 1 and 2.  Writes cofactor_strength.json."""
import glob, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from expansion_probe import Prober
from cofactor_probe import Prober2
from indep_closure import ClassClosure
from test_closure import CERTS
out = {}
for depth in (1, 2):
    res = {'closure': [], 'expansion': [], 'expansion+cofactor': []}
    t = time.time()
    for fn in sorted(glob.glob(os.path.join(CERTS, '*.json'))):
        d = json.load(open(fn))
        if d['method'] != 'algebraic':
            continue
        E = [(tuple(u), tuple(v)) for u, v in d['edges']]
        name = os.path.basename(fn)
        if ClassClosure(d['P'], E, False, True).run() is not None:
            res['closure'].append(name)
        if Prober(d['P'], E, False, 4).run(depth=depth, time_cap=20)['refuted']:
            res['expansion'].append(name)
        if Prober2(d['P'], E, False, 4).run(depth=depth, time_cap=20)['refuted']:
            res['expansion+cofactor'].append(name)
    res['seconds'] = round(time.time() - t, 1)
    out[f'depth{depth}'] = res
    print(depth, {k: (len(v), v) if isinstance(v, list) else v for k, v in res.items()}, flush=True)
json.dump(out, open(os.path.join(HERE, 'cofactor_strength.json'), 'w'), indent=1)
