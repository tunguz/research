#!/usr/bin/env python3
"""Is any Z2 class equivalent to a sub-configuration of the E57 ray set?
Necessary condition for (anti)unitary equivalence: every overlap |<u,v>|^2 of the
configuration must occur among the E57 ray overlaps.  Numerical (1e-9)."""
import json, itertools, math, os
import numpy as np
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
w = complex(-0.5, math.sqrt(3) / 2)
d = json.load(open(os.path.join(ROOT, 'search/results/e57_bases_only.json')))
R = np.array([[p + q * w for p, q in r] for r in d['rays']])
R = R / np.linalg.norm(R, axis=1, keepdims=True)
G = np.abs(R.conj() @ R.T) ** 2
e57 = sorted(set(round(x, 9) for x in G.flatten()))
cfgs = {c['name']: c for c in json.load(open(os.path.join(ROOT, 'attack/povm/families/data/cfg_eis.json')))}
out = {'n_e57_rays': len(R), 'e57_overlap_values': e57}
for t, n in [('c152', 'eis21_23:Z6c_13_o6'), ('c157', 'eis21_23:Z6c_25_o6'), ('c098', 'eis19_16:Z6c_15_o6')]:
    B = np.array([[complex(*z) for z in u] for b in cfgs[n]['alice'] for u in b])
    B = B / np.linalg.norm(B, axis=1, keepdims=True)
    H = np.abs(B.conj() @ B.T) ** 2
    vals = sorted(set(round(x, 9) for x in H.flatten()))
    missing = [v for v in vals if not any(abs(v - e) < 1e-8 for e in e57)]
    out[t] = {'config': n, 'overlap_values': vals, 'values_not_in_E57': missing,
              'equivalent_to_E57_subconfig_possible': not missing}
    print(t, n, 'overlaps', vals, 'not in E57:', missing)
print('E57 overlaps', e57)
json.dump(out, open('e57_overlap_check.json', 'w'), indent=1)
