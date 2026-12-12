#!/usr/bin/env python3
"""Step 6: cluster the 250 archived maximisers (w_map.jsonl, input data) up to the
independently enumerated 72-element group, at the track's tolerance 2e-5 and at others."""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from vcommon import *

syms = enumerate_symmetries(6)
src = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape', 'w_map.jsonl')
recs = [json.loads(l) for l in open(src)]
Gs = [np.array([[complex(*zz) for zz in row] for row in r['G']]) for r in recs]
out = {}
for tol in (2e-5, 1e-4, 1e-3):
    reps = []
    for G in Gs:
        if not any(min(np.linalg.norm(act_G(s, G) - R) for s in syms) < tol for R in reps):
            reps.append(G)
    out[str(tol)] = len(reps)
    print('tol', tol, 'distinct up to symmetry', len(reps), flush=True)
json.dump(out, open(os.path.join(HERE, 'step6_cluster.json'), 'w'), indent=1)
