#!/usr/bin/env python3
"""Compare the independent run (indep_real.py output) with the track's outside_region.json."""
import json
import sys

rows = {r['core']: r for r in (json.loads(l) for l in open(sys.argv[1]))}
trk = {r['core']: r for r in json.load(open(sys.argv[2]))['rows']}
mine_real = {k for k, r in rows.items() if r['box_realized']}
trk_real = {k for k, r in trk.items() if r['realized_in_real3_box']}
common = set(rows) & set(trk)
print('cores compared', len(common), 'of track', len(trk))
print('realized in box: mine', len(mine_real & common), 'track', len(trk_real & common))
print('both', len(mine_real & trk_real), 'mine only', sorted(mine_real - trk_real), 'track only', sorted((trk_real - mine_real) & common))
viol = [k for k in mine_real if rows[k]['box_best']['slack'] < 0]
print('my first box realizations violating triangle:', len(viol), 'of', len(mine_real))
print('my first box realizations inside region (slack>0 and s1/s3<=26):',
      sorted(k for k in mine_real if rows[k]['box_best']['slack'] > 0 and rows[k]['box_best']['s1/s3'] <= 26))
ex = [s for k in mine_real for s in rows[k].get('box_extra_slacks', [])]
print('extra box realizations:', len(ex), 'max slack', max(ex) if ex else None, 'n with slack>=0', sum(s >= 0 for s in ex))
reg_strict = sorted(k for k, r in rows.items() if r['region_realized_strict_inside'] > 0)
reg_any = sorted(k for k, r in rows.items() if r['region_n_realized'] > 0)
print('region search: cores with ANY realization on closed region', reg_any, 'strictly inside', reg_strict)
small = sorted(((r['region_best']['cost'], k, r['region_best']['slack'], r['region_best']['s1/s3']) for k, r in rows.items()))[:20]
print('smallest region costs (cost, core, slack, s1/s3):')
for c in small:
    print('   %.2e  core %d  slack %.2e  s1/s3 %.2f' % c)
# ray distinctness of first box realizations
rd = sorted((rows[k]['box_best']['min_ray_dist_edges'], rows[k]['box_best']['min_ray_dist_all'], k) for k in mine_real)
print('least ray distance among edge vertices (first realization), 10 smallest:', [('%.1e' % a, '%.1e' % b, k) for a, b, k in rd[:10]])
sig = sorted((rows[k]['box_best']['J_sigma_min'], k) for k in mine_real)
print('smallest Jacobian sigma_min (first realization):', [('%.1e' % a, k) for a, k in sig[:8]])
mx = [max(rows[k].get('box_extra_min_ray_dist_edges', [0]) + [rows[k]['box_best']['min_ray_dist_edges']]) for k in mine_real]
print('cores whose best-separated realization still has edge-vertex ray distance < 1e-6:',
      sorted(k for k, m in zip(mine_real, mx) if m < 1e-6))
