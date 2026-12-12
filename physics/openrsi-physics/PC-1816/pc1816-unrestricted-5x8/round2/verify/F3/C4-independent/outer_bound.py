#!/usr/bin/env python3
"""Rigorous (floating-point-certified) outer bound on W from the 16 certified Gell-Mann support upper bounds:
for G in W, c_k = Tr(lambda_k G) lies in [-ub(-lambda_k), ub(+lambda_k)], so
||G - I/3||_F^2 = sum_k c_k^2 / 2 <= R^2 := sum_k max(ub+, ub-)^2 / 2 (clipped at 0), and every
eigenvalue lies in [1/3 - sqrt(2/3) R, 1/3 + sqrt(2/3) R].  Then check the two state conditions of
attack/README section 1.1 on the worst spectrum compatible with ||d|| <= R:
(i) s1 < s2 + s3, (ii) s1 <= 2 m s3  (s_i = sqrt(lambda_i))."""
import glob, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
out = {}
for f in sorted(glob.glob(os.path.join(HERE, 'data', 'class_*.json'))):
    r = json.load(open(f))
    if r['W_type'] != 'larger than {I/3}':
        continue
    labs = sorted(set(k[:-2] for k in r['support']))
    R2 = 0.0
    for lab in labs:
        up = max(r['support'][lab + '+1']['cert_bound'], 0.0); dn = max(r['support'][lab + '-1']['cert_bound'], 0.0)
        R2 += max(up, dn) ** 2 / 2
    R = np.sqrt(R2)
    lo, hi = 1 / 3 - np.sqrt(2 / 3) * R, 1 / 3 + np.sqrt(2 / 3) * R
    # worst cases on the sphere ||d|| <= R in the traceless spectral plane: scan the circle of radius R (and inside it the
    # conditions are monotone in the radius along each ray for these small radii; scan radii too)
    worst_tri, worst_ratio = np.inf, np.inf
    for rad in np.linspace(0, R, 41):
        for th in np.linspace(0, 2 * np.pi, 721):
            d = rad * (np.cos(th) * np.array([1, -1, 0]) / np.sqrt(2) + np.sin(th) * np.array([1, 1, -2]) / np.sqrt(6))
            lam = np.sort(1 / 3 + d)[::-1]
            if lam[2] <= 0:
                worst_tri = -np.inf; worst_ratio = 0; continue
            s = np.sqrt(lam)
            worst_tri = min(worst_tri, s[1] + s[2] - s[0]); worst_ratio = min(worst_ratio, s[2] / s[0])
    out[r['name']] = {'m': r['m'], 'R_frobenius_bound': float(R), 'eig_outer_interval': [float(lo), float(hi)],
                      'min_triangle_slack_s2+s3-s1': float(worst_tri), 'min_s3_over_s1': float(worst_ratio),
                      'condition_ii_threshold_1_over_2m': 1 / (2 * r['m']),
                      'state_conditions_cut_nothing': bool(worst_tri > 0 and worst_ratio > 1 / (2 * r['m']))}
    print(r['name'], 'R %.4f eig in [%.4f, %.4f] tri-slack >= %.4f s3/s1 >= %.4f cut-nothing %s' % (
        R, lo, hi, worst_tri, worst_ratio, out[r['name']]['state_conditions_cut_nothing']))
json.dump(out, open(os.path.join(HERE, 'data', 'outer_bound.json'), 'w'), indent=1)
print('all cut nothing:', all(v['state_conditions_cut_nothing'] for v in out.values()),
      'global eig outer interval [%.4f, %.4f]' % (min(v['eig_outer_interval'][0] for v in out.values()), max(v['eig_outer_interval'][1] for v in out.values())))
