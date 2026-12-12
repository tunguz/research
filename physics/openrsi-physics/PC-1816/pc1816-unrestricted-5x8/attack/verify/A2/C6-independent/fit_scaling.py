#!/usr/bin/env python3
"""Fit own fixed-state minima vs g3 (s1 = 1) to leading power x (1 + a1 g3 + a2 g3^2 + a3 g3^3)."""
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, 'results', 'scaling_P4B11.json')))
res = {}
for key, lead, p in (('P4B11:0', 2.0, 3), ('P4B11:22', 2.0, 4), ('P4B11:15', 2.0, 4), ('P4B11:17', 1.0, 2)):
    rec = d.get(key, {})
    for line in ('s2=1', 's2=1-s3'):
        pts = sorted((v['g3'], v['min']) for kk, v in rec.items() if kk.startswith(line + '|'))
        if not pts:
            continue
        g = np.array([q[0] for q in pts]); y = np.array([q[1] for q in pts])
        ratio = y / (lead * g ** p)
        # fit only well-converged points (g3 >= 1/1000) with a cubic in g3
        sel = g >= 1e-3
        A = np.vstack([g[sel] ** j for j in range(4)]).T
        coef = np.linalg.lstsq(A, ratio[sel], rcond=None)[0] if sel.sum() >= 4 else None
        res[f'{key}|{line}'] = {'form': f'{lead:g} g3^{p}', 'points': [[float(a), float(b), float(r)] for a, b, r in zip(g, y, ratio)],
                                'cubic_fit_ratio_coeffs': None if coef is None else coef.tolist()}
        print(key, line, 'form', f'{lead:g} g3^{p}')
        for a, b, r in zip(g, y, ratio):
            print(f'   g3={a:.6g}  min={b:.10e}  min/form={r:.8f}  1-ratio={1-r:.3e}')
        if coef is not None:
            print('   cubic fit of ratio: ' + ' '.join(f'{c:+.4f}' for c in coef))
json.dump(res, open(os.path.join(HERE, 'results', 'scaling_fit.json'), 'w'), indent=1)
