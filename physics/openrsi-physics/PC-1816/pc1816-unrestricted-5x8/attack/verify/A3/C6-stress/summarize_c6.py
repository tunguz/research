#!/usr/bin/env python3
"""Collect the C6 stress-test results into C6_summary.json (reads the JSON files of this folder)."""
import json, os
import numpy as np
H = os.path.dirname(os.path.abspath(__file__))
L = lambda f: json.load(open(os.path.join(H, f))) if os.path.exists(os.path.join(H, f)) else None
A = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cegar5x8/results/outside_region.json'))
rep = L('repro_outside.json'); ac = L('analyze_cont.json'); a4 = L('analyze_cont_first4.json')
dc = L('distinct_check.json'); bc = L('branch_check.json'); pc = L('pos_control.json')
fo = L('fo_check.json')
def partial(f):
    p = os.path.join(H, f)
    if not os.path.exists(p): return None
    try: return json.load(open(p))
    except Exception: return None
rm = partial('region_more_merged.json')
ub_rows = []
if os.path.exists(os.path.join(H, 'unbounded_check.log')):
    for l in open(os.path.join(H, 'unbounded_check.log')):
        if l.startswith('{"core'): ub_rows.append(json.loads(l))
a = {r['core']: r for r in A['rows']}
out = {}
out['repro'] = {'tested': rep['tested'], 'realized': rep['realized'], 'realized_violating_triangle': rep['realized_violating_triangle'],
                'realized_inside_region': rep['realized_inside_region'],
                'classification_mismatches_vs_archive': [r['core'] for r in rep['rows'] if r['realized'] != a[r['core']]['realized_in_real3_box']],
                'nonrealized_best_residual_identical': sum(abs(r['residual2'] - a[r['core']]['residual2']) <= 1e-12 * a[r['core']]['residual2'] for r in rep['rows'] if not r['realized'])}
out['realization_checks'] = ac['summary'] if ac and 'summary' in ac else None
cont = (a4['cont'] if a4 else []) + (ac['cont'] if ac else [])
out['continuation'] = {'cores': len(cont), 'inside_found': [c['core'] for c in cont if c['inside']],
                       'slack>0_but_s1/s3>26': [[c['core'], c['best_realized']['slack'], c['best_realized']['ratio'], c['best_realized']['res2']] for c in cont if c['best_realized']['slack'] > 0],
                       'max_slack_with_s1/s3<=26': max([c['best_realized']['slack'] for c in cont if c['best_realized']['ratio'] <= 26] or [None])}
out['positive_controls'] = pc
out['distinct_rays'] = {k: v for k, v in dc.items() if k != 'rows'} if dc else None
out['exact_attempts_on_261_353'] = {k: {kk: vv for kk, vv in v.items() if kk != 'edges'} for k, v in fo.items()} if fo else None
out['branch'] = {'d0': bc['d0'], 'deep': bc.get('summary')} if bc else None
if rm:
    rows = rm['rows']
    out['region_multistart_fresh_seeds'] = {'tested': len(rows), 'tested_realized_outside': sum(r['realized_outside'] for r in rows),
                                            'inside_found': [r['core'] for r in rows if r['inside_ok']],
                                            'min_residual2': min(r['residual2'] for r in rows),
                                            'active_at_best': {k: sum(1 for r in rows if '+'.join(r['active'] or []) == k) for k in {'+'.join(r['active'] or []) for r in rows}},
                                            'partial': rm.get('partial')}
gen = []
for r in ub_rows:
    if r['realized']:
        s = np.array(r['amplitudes']); g = s ** 2 / s[0] ** 2
        gen.append([r['core'], r['unbounded_best'], float(g.min()), bool(g.min() > 1e4 * np.sqrt(r['unbounded_best'])), r['slack'], r['s1/s3']])
out['unbounded_state_check_of_70_nonrealized'] = {'tested': len(ub_rows), 'realized_unbounded': [x[0] for x in gen],
    'realized_with_gmin>1e4*|res|(nondegenerate)': [[x[0], x[2], x[5]] for x in gen if x[3]],
    'realized_inside_region': [x[0] for x in gen if x[4] > 1e-8 and x[5] <= 26], 'rows': gen}
json.dump(out, open(os.path.join(H, 'C6_summary.json'), 'w'), indent=1, default=str)
print(json.dumps({k: (v if k not in ('positive_controls',) else {'all_reached_inside': v['all_reached_inside']}) for k, v in out.items()}, indent=1, default=str)[:6000])
