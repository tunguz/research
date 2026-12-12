#!/usr/bin/env python3
"""Collect the machine-readable numbers of the C8 stress test into c8_stress_results.json (data only)."""
import glob
import json
import os

import c8lib as L

H = L.HERE
out = {}
rc = json.load(open(os.path.join(H, 'rerun_cores.json')))
rows = rc['rows']
out['rerun_cores'] = {
    'cores': len(rows),
    'identical_to_track': sum(r['rel_diff_vs_track'] == 0.0 for r in rows),
    'max_rel_diff_vs_track': max(r['rel_diff_vs_track'] for r in rows),
    'realizable_at_tol_1e-20': [r['core'] for r in rows if r['realizable_tol1e-20']],
    'least_residual2': min(r['best_residual2'] for r in rows),
    'least_core': min(rows, key=lambda r: r['best_residual2'])['core'],
    'least_core_abs_s_over_smax': min(rows, key=lambda r: r['best_residual2'])['G']['abs_s_over_smax'],
    'best_point_pinned_(max|s|/SMAX>0.99)': sum(max(r['G']['abs_s_over_smax']) > 0.99 for r in rows),
    'probes': [{'core': p['core'], 'start': p['start_residual2'],
                'steps': [(s['SMAX'], s['residual2'], s['G']['abs_s_over_smax']) for s in p['steps']]} for p in rc['probes']],
}
dr = json.load(open(os.path.join(H, 'rerun_drops_p0of1_smax7.json')))
out['rerun_drops_smax7_64_new_seeds'] = {'tested': len(dr['rows']), 'todo': dr['todo'],
                                         'flipped_to_realizable': [(r['core'], r['drop_index']) for r in dr['rows'] if r['realizable_now']],
                                         'min_new_residual2': min(r['new_best_residual2'] for r in dr['rows'])}
rel = []
for fn in sorted(glob.glob(os.path.join(H, 'relax_drops_*.json'))):
    rel += json.load(open(fn))['rows']
cls = {}
for r in rel:
    cls[r['class_at_SMAX11']] = cls.get(r['class_at_SMAX11'], 0) + 1
out['relax_drops_smax11'] = {'tested': len(rel), 'classes': cls,
                             'min_residual2_at_smax11': min(r['steps'][1]['residual2'] for r in rel) if rel else None,
                             'residual_decreased_when_bound_relaxed': sum(r['steps'][1]['residual2'] < r['steps'][0]['residual2'] for r in rel)}
for fn in glob.glob(os.path.join(H, 'valley_smax*.json')):
    v = json.load(open(fn))
    out[os.path.basename(fn)[:-5]] = [{'label': x['label'], 'first': (x['trajectory'][0]['residual2'], max(map(abs, x['trajectory'][0]['s']))),
                                        'last': (x['trajectory'][-1]['residual2'], max(map(abs, x['trajectory'][-1]['s'])))} for x in v]
if os.path.exists(os.path.join(H, 'smax_sweep.json')):
    out['smax_sweep_stock_real3'] = [(r['core'], r['SMAX'], r['best_residual2'], r['starts_below_TOL_1e-20'])
                                     for r in json.load(open(os.path.join(H, 'smax_sweep.json')))['rows']]
for nm in ('model_crosscheck_repro', 'crosscheck3', 'crosscheck3_big'):
    p = os.path.join(H, nm + '.json')
    if os.path.exists(p):
        out[nm] = json.load(open(p))['stats']
out['archived_embed'] = json.load(open(os.path.join(H, 'archived_embed.json')))['summary']
with open(os.path.join(H, 'c8_stress_results.json'), 'w') as f:
    json.dump(out, f, indent=1)
print(json.dumps({k: v for k, v in out.items() if k not in ('rerun_cores',)}, indent=1)[:4000])
print(json.dumps({k: v for k, v in out['rerun_cores'].items() if k != 'probes'}))
