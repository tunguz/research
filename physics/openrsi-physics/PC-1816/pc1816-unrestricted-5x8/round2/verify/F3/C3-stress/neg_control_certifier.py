#!/usr/bin/env python3
"""Negative control of the exact certifier: the 12 cover columns are feasible
(exact POVMs), so certify() must NOT return 'infeasible' for any of them; it
must return 'feasible' (exact LP vertex).  Also every 2-word subset of a cover
column is feasible, so a set {w1, w2} inside a column must not be certified."""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_lower as CL
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
CL.init()
res = json.load(open(os.path.join(FAM, 'data', 't1cg_mubF6_s5_000-001-002-004-010.json')))
cover = [int(h, 16) for h in res['int_cover_hex']]
out = []
for i, c in enumerate(cover):
    r = CL.certify((i, c))
    out.append({'col': i, 'verdict': r['verdict'], 'margin': r.get('margin'), 'cert': r.get('cert')})
rng = np.random.default_rng(3)
pairs = []
for i, c in enumerate(cover):
    bits = [b for b in range(729) if (c >> b) & 1]
    for _ in range(3):
        a, b = rng.choice(bits, 2, replace=False)
        r = CL.certify((i, (1 << int(a)) | (1 << int(b))))
        pairs.append(r['verdict'])
summ = {'cover_columns': out, 'pair_verdicts': {v: pairs.count(v) for v in set(pairs)},
        'any_feasible_set_wrongly_certified': any(o['verdict'] == 'infeasible' for o in out) or ('infeasible' in pairs)}
json.dump(summ, open(os.path.join(HERE, 'neg_control_certifier.json'), 'w'), indent=1)
print(json.dumps(summ, indent=1))
