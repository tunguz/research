#!/usr/bin/env python3
"""Collect this stress test's results into results/C1_stress_summary.json."""
import json, glob
orig = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(
    '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors/results/cg_e57_six.jsonl')}
rows = []
tot = {'primal_infeasible': 0, 'verified_infeasible': 0, 'overturned': 0, 'dual_fail': 0}
minmargin = None
for fn in sorted(glob.glob('results/rerun_*.jsonl')):
    for l in open(fn):
        r = json.loads(l)
        o = orig[tuple(r['idx'])]
        s = r['oracle_stats']
        for k in tot:
            tot[k] += s[k]
        if s['min_verified_margin'] is not None:
            minmargin = s['min_verified_margin'] if minmargin is None else min(minmargin, s['min_verified_margin'])
        rows.append({'idx': r['idx'], 'track_lb': o['lb'], 'robust_lb': r['lb'], 'status': r['status'],
                     'iters': r['iters'], 'overturned': s['overturned'], 'primal_infeasible': s['primal_infeasible'],
                     'min_verified_margin': s['min_verified_margin'], 'wall_s': round(r['wall'])})
rows.sort(key=lambda t: t['track_lb'])
out = {'n_reverified': len(rows), 'all_robust_lb_gt_7': all(t['robust_lb'] > 7 for t in rows),
       'min_robust_lb': min(t['robust_lb'] for t in rows), 'oracle_totals': tot,
       'min_verified_dual_margin': minmargin, 'rows': rows}
json.dump(out, open('results/C1_stress_summary.json', 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'rows'}, indent=1))
for t in rows:
    print(t)
