#!/usr/bin/env python3
"""Spot check: recompute the squared residual at the stored minimizers (core_table.json z_best) of
the 10 numerically-resting cores with an independent residual formula; report state and slacks."""
import json, os, sys
import numpy as np
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
CORES = os.path.normpath(os.path.join(HERE, '../../../state/cores'))
sys.path.insert(0, CORES)
import region_real as RR  # read-only import, only for the (u,v)->state map
T = json.load(open(os.path.join(CORES, 'core_table.json')))['cores']
tb = json.load(open(os.path.join(CORES, 'results/P4B11_table.json')))
ten = [5, 6, 8, 10, 13, 15, 16, 17, 24, 27]
out = {}
for r in T:
    if r['source'] != '4x11' or r['index'] not in ten:
        continue
    k = r['index']
    ce = [tuple(map(tuple, e)) for e in tb[str(k)]['edges_compressed']]
    P = tb[str(k)]['P']
    z = np.array(r['z_best'])
    nv = 3 * P
    V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
    g, _ = RR.Region(15, 'closed').state(z[6 * nv:6 * nv + 2])
    res = 0.0
    for x in range(P):
        for i in range(3):
            for j in range(i, 3):
                d = np.vdot(V[3 * x + i], V[3 * x + j]) - (1.0 if i == j else 0.0)
                res += abs(d) ** 2
    for (x, i), (y, j) in ce:
        d = np.vdot(V[3 * x + i], g * V[3 * y + j])
        res += abs(d) ** 2
    s = np.sqrt(g / g[0])
    out[k] = {'recomputed_res2': res, 'table_min': r['min_residual2_over_region'], 'found_by': r['min_found_by'],
              's': s.tolist(), 'slack_2m(s3-1/30)': float(s[2] - 1 / 30), 'tri_slack': float(s[1] + s[2] - 1)}
    print(k, '%.4e' % res, '%.4e' % r['min_residual2_over_region'], r['min_found_by'], np.round(s, 6), '%.1e' % (s[2] - 1 / 30), '%.1e' % (s[1] + s[2] - 1))
json.dump(out, open(os.path.join(HERE, 'results', 'spot_residual.json'), 'w'), indent=1)
