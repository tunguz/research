#!/usr/bin/env python3
"""Compile C6 check: compare table and own minima with 2 g3^3, 2 g3^4, g3^2 (g3 = 1/(2m)^2)."""
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
T = json.load(open(os.path.join(ROOT, 'attack/state/cores/core_table.json')))['cores']
out = {}
for src, m in (('4x11', 15), ('5x8', 13)):
    g3 = 1.0 / (2 * m) ** 2
    forms = {'2g3^3': 2 * g3 ** 3, '2g3^4': 2 * g3 ** 4, 'g3^2': g3 ** 2}
    rows = {c['index']: c for c in T if c['source'] == src}
    own_f = os.path.join(HERE, 'results', f'track_points_{src}.json')
    own = json.load(open(own_f)) if os.path.exists(own_f) else {}
    tab = []
    for k, c in sorted(rows.items()):
        v = c['min_residual2_over_region']
        best = min(forms, key=lambda f: abs(np.log(v / forms[f])))
        o = own.get(str(k), {})
        ov = min([x for x in (o.get('own_trf_polish_fixed_state'), (o.get('own_brent_edge') or {}).get('min')) if x is not None] or [np.nan])
        tab.append({'core': k, 'table_min': v, 'nearest_form': best, 'table_ratio': v / forms[best],
                    'own_min': ov, 'own_ratio': ov / forms[best] if ov == ov else None,
                    'rounds_to_same_3sig': f'{v:.2e}' == f'{forms[best]:.2e}'})
    out[src] = {'g3': g3, 'forms': forms, 'forms_3sig': {f: f'{x:.2e}' for f, x in forms.items()}, 'rows': tab}
json.dump(out, open(os.path.join(HERE, 'results', 'compare_forms.json'), 'w'), indent=1)
for src in out:
    print(src, out[src]['forms_3sig'])
    for r in out[src]['rows']:
        if abs(np.log(r['table_ratio'])) < 0.05:
            print(f"  core {r['core']:3d} table {r['table_min']:.10e} {r['nearest_form']} ratio {r['table_ratio']:.6f} "
                  f"3sig-match {r['rounds_to_same_3sig']} own {r['own_min']:.10e}" + (f" own-ratio {r['own_ratio']:.6f}" if r['own_ratio'] else ''))
