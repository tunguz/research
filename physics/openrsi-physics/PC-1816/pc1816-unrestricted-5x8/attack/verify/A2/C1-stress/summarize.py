#!/usr/bin/env python3
"""Collect the stress results into stress_summary.json (and re-check control core43-minus-4)."""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stress as S  # noqa: E402
RR = S.RR

T = json.load(open(os.path.join(S.CORES, 'core_table.json')))['cores']
rep = {f"{c['source']}:{c['index']}": c['min_residual2_over_region'] for c in T}
r1 = json.load(open(os.path.join(HERE, 'stress_results.json')))
r2 = json.load(open(os.path.join(HERE, 'stress2_results.json')))
out = {}
# control re-check: core 43 minus edge 4, report every interior sub-tol start among the first 6
c43 = [c for c in T if c['source'] == '5x8' and c['index'] == 43][0]
ce, P = S.compress([tuple(map(tuple, e)) for e in c43['edges']])
e4 = [e for i, e in enumerate(ce) if i != 4]
pb = RR.Problem(P, e4, 13, 'closed')
rows = []
for k in range(6):
    c, z, nf, _ = RR.one_start((P, e4, 13, 'closed', 70000 + 400 + k, 1200))
    inf = pb.state_info(z)
    rows.append({'seed': 70400 + k, 'cost': c, 's': inf['amplitudes_s1_1'], 'interior': bool(RR.interior(inf))})
out['control_core43_minus4_recheck'] = rows
out['positive_controls'] = {k: v for k, v in r1['C'].items()}
out['edge_scans'] = {k: {'min': min(x[1] for x in v['scan']),
                         'argmin_s2': min(v['scan'], key=lambda x: x[1])[0], 'reported': rep[k]}
                     for k, v in r1['A'].items()}
out['core43_approach_s2_to_1'] = r2['E']
out['core100_branch2'] = {k: v for k, v in r2['F'].items() if k != 'z'}
B = {}
for tag, v in r1['B'].items():
    B[tag] = {'starts': len(v), 'min': min(r['cost'] for r in v), 'n_below_1e-20': sum(r['cost'] < 1e-20 for r in v),
              'reported': rep[tag]}
out['fresh_starts_10_cores_2500nfev'] = B
D = {}
for tag, v in r2['D'].items():
    D[tag] = {'starts': len(v), 'min': min(r['cost'] for r in v), 'n_below_1e-20': sum(r['cost'] < 1e-20 for r in v),
              'reported': rep[tag]}
out['fresh_starts_all_cores_2000nfev'] = D
out['totals'] = {'fresh_starts': sum(x['starts'] for x in B.values()) + sum(x['starts'] for x in D.values()),
                 'sub_1e-20_any': sum(x['n_below_1e-20'] for x in B.values()) + sum(x['n_below_1e-20'] for x in D.values()),
                 'cores_with_new_min_below_reported': sorted(
                     [(k, x['min'], x['reported']) for k, x in list(D.items()) + list(B.items()) if x['min'] < 0.999 * x['reported']],
                     key=lambda t: t[1] / t[2])}
json.dump(out, open(os.path.join(HERE, 'stress_summary.json'), 'w'), indent=1)
print(json.dumps(out['control_core43_minus4_recheck'], indent=0))
print(json.dumps(out['edge_scans'], indent=0))
print(json.dumps(out['totals'], indent=0)[:1500])
