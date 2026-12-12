#!/usr/bin/env python3
"""Compare the track's per-core minima (core_table.json, read-only) and this folder's stress minima
with the claimed closed forms 2 g3^3, 2 g3^4, g3^2 (g3 = 1/(2m)^2) and with the exact-unitary
minimum of core 18, F(g3) = g3^3 (2 + g3) / (1 + g3)^2 (see core18_hard_min.py)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
CORES = os.path.normpath(os.path.join(HERE, '../../../state/cores'))
table = json.load(open(os.path.join(CORES, 'core_table.json')))['cores']
stress = {}
for f in ('results/stress_4x11.json', 'results/stress_4x11_b.json'):
    p = os.path.join(HERE, f)
    if os.path.exists(p):
        stress.update(json.load(open(p)))

out = {'forms': {}, 'cores': []}
for m in (15, 13):
    g3 = 1.0 / (2 * m) ** 2
    out['forms'][str(m)] = {'g3': g3, '2g3^3': 2 * g3 ** 3, '2g3^4': 2 * g3 ** 4, 'g3^2': g3 ** 2,
                            'F18=g3^3(2+g3)/(1+g3)^2': g3 ** 3 * (2 + g3) / (1 + g3) ** 2}
for c in table:
    m = c['m']
    g3 = 1.0 / (2 * m) ** 2
    r = c['min_residual2_over_region']
    s = stress.get(str(c['index'])) if c['source'] == '4x11' else None
    best = min(r, s['stress_min']) if s else r
    forms = {'2g3^3': 2 * g3 ** 3, '2g3^4': 2 * g3 ** 4, 'g3^2': g3 ** 2,
             'F18': g3 ** 3 * (2 + g3) / (1 + g3) ** 2}
    near = min(('2g3^3', '2g3^4', 'g3^2'), key=lambda k: abs(best / forms[k] - 1))
    out['cores'].append({'source': c['source'], 'index': c['index'], 'table_min': r,
                         'stress_min': s['stress_min'] if s else None, 'best': best,
                         'nearest_claimed_form': near, 'ratio_best_over_form': best / forms[near],
                         'ratio_best_over_F18': best / forms['F18'],
                         'within_1e-2_of_form': abs(best / forms[near] - 1) < 1e-2})
json.dump(out, open(os.path.join(HERE, 'results', 'closed_form_check.json'), 'w'), indent=1)
for src in ('4x11', '5x8'):
    rows = [x for x in out['cores'] if x['source'] == src]
    for form in ('2g3^3', '2g3^4', 'g3^2'):
        sel = [x for x in rows if x['nearest_claimed_form'] == form and x['within_1e-2_of_form']]
        rat = sorted(x['ratio_best_over_form'] for x in sel)
        print(f'{src} {form}: {len(sel)} cores within 1% (ratios {rat[0]:.6f} .. {rat[-1]:.6f}): '
              f'{[x["index"] for x in sel]}' if sel else f'{src} {form}: none')
    other = [x['index'] for x in rows if not x['within_1e-2_of_form']]
    print(f'{src}: {len(other)} cores not within 1% of any claimed form: {other}')
