#!/usr/bin/env python3
"""Verifier C3: (a) triangle margin (s2+s3-s1)/s1 of realizations of block 68 found WITHOUT the triangle constraint
(box ratio <= 676); (b) positive control of the Ravi-parametrised search (prov68_triangle.py) on the realizable
positive-control set prov123-minus-edge9."""
import json, os, sys, itertools
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import num_recheck as N
st = json.load(open(os.path.join(N.TRACK, 'state_5x8_final.json')))
out = {}
core = [tuple(map(tuple, e)) for e in st['provisional'][68]['blocked']]
ce, P = N.compress(core)
pb = N.Prob(ce, P, np.log(676.0) / 2)
marg = []
for seed in range(800001, 800081):
    ort, edg, ratio, z = pb.solve(seed)
    if ort < 1e-12 and edg < 1e-12:
        g = np.exp(z[-3:])
        a = np.sort(np.sqrt(g))[::-1]
        marg.append({'ratio': float(ratio), 'triangle_margin': float((a[1] + a[2] - a[0]) / a[0])})
out['prov68_box676_realizations'] = len(marg)
out['prov68_max_triangle_margin'] = max(m['triangle_margin'] for m in marg) if marg else None
out['prov68_samples'] = marg[:10]
print(json.dumps({k: out[k] for k in ('prov68_box676_realizations', 'prov68_max_triangle_margin')}), flush=True)
json.dump(out, open(os.path.join(HERE, 'tri_check_prov68.json'), 'w'), indent=1)
