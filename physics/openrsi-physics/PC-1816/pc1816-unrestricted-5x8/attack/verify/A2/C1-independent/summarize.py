#!/usr/bin/env python3
"""Merge sweep outputs and summarize the independent re-check against the track's table."""
import glob
import json

import numpy as np

D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C1-independent'
res = {}
nb, ns = {}, {}
for f in sorted(glob.glob(D + '/results/sweep*.json')):
    for k, v in json.load(open(f)).items():
        nb[k] = nb.get(k, 0) + v['my_n_below_1e20']
        ns[k] = ns.get(k, 0) + len(v['my_starts'])
        if k not in res or v['my_min'] < res[k]['my_min']:
            res[k] = dict(v)
for k in res:
    res[k]['my_n_below_1e20'] = nb[k]
    res[k]['n_starts_all_passes'] = ns[k]
summ = {'n_cores_checked': len(res)}
for src in ('4x11', '5x8'):
    rows = [v for v in res.values() if v['source'] == src]
    if not rows:
        continue
    my = np.array([r['my_min'] for r in rows])
    tr = np.array([r['track_min'] for r in rows])
    comb = np.minimum(my, tr)
    zpen = np.array([r['track_zbest_recomputed_penalized'] for r in rows])
    zpol = np.array([r['track_zbest_polar_exact_unitary'] for r in rows])
    lower = sorted([(r['my_min'] / r['track_min'], r['index'], r['my_min'], r['track_min']) for r in rows])[:10]
    summ[src] = {
        'n': len(rows),
        'my_min_range': [float(my.min()), float(np.median(my)), float(my.max())],
        'track_min_range': [float(tr.min()), float(np.median(tr)), float(tr.max())],
        'combined_min_range': [float(comb.min()), float(np.median(comb)), float(comb.max())],
        'n_my_starts_below_1e-20': int(sum(r['my_n_below_1e20'] for r in rows)),
        'n_my_min_below_track_by_>10pct': int(np.sum(my < 0.9 * tr)),
        'n_my_min_below_track_by_>2x': int(np.sum(my < 0.5 * tr)),
        'lowest_ratios_my_over_track': [{'index': i, 'ratio': q, 'my': a, 'track': b} for q, i, a, b in lower],
        'n_my_minimizer_on_2m_edge': int(sum(r['my_state']['on_2m_edge'] for r in rows)),
        'my_minimizer_s3_range': [min(r['my_state']['s3'] for r in rows), max(r['my_state']['s3'] for r in rows)],
        'zbest_recomputed_vs_table_max_relerr': float(np.max(np.abs(zpen - tr) / tr)),
        'zbest_mismatch_>1pct': [r['index'] for r in rows
                                 if abs(r['track_zbest_recomputed_penalized'] - r['track_min']) > 0.01 * r['track_min']],
        'zbest_polar_over_penalized_max': float(np.max(zpol / zpen)),
        'total_starts': int(sum(r['n_starts_all_passes'] for r in rows)),
    }
json.dump({'summary': summ, 'per_core': res}, open(D + '/results/merged.json', 'w'), indent=1)
print(json.dumps(summ, indent=1))
