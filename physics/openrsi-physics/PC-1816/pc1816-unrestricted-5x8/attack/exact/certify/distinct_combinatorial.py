#!/usr/bin/env python3
"""For saved cores without a certificate, try the combinatorial closure WITH the distinct-ray
assumption of the original SAT model (Alice's rays pairwise distinct across settings).
Certificates written here carry assumptions.distinct_rays = true.

usage: distinct_combinatorial.py STATE_JSON P TAG
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_engine as E  # noqa: E402

state, P, tag = sys.argv[1], int(sys.argv[2]), sys.argv[3]
cores = json.load(open(state))['cores']
outdir = os.path.join(HERE, 'certificates')
new = []
for k, core in enumerate(cores):
    path = os.path.join(outdir, f'{tag}_core{k:03d}.json')
    if os.path.exists(path):
        continue
    edges = [tuple(map(tuple, e)) for e in core]
    cert, _ = E.certify_combinatorial(P, edges, True)
    if cert is not None:
        cert['source'] = {'tag': tag, 'core_index': k}
        with open(path, 'w') as f:
            json.dump(cert, f)
        new.append(k)
print(json.dumps({'tag': tag, 'new_certificates_with_distinct_rays': new}))
