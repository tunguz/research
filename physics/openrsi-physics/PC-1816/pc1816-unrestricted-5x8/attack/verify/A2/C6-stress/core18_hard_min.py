#!/usr/bin/env python3
"""Core 18 of the 4x11 list (edges (1,1)-(2,0),(1,1)-(2,1),(1,1)-(3,0),(1,1)-(3,2),(2,2)-(3,1)).

With EXACT orthonormal bases the squared residual of the five G-adjacency equations is
    R(a,b,c) = 2|Ga|^2 - |a^*Gb|^2 - |a^*Gc|^2 + |b^*Gc|^2,
a = phi_{1,1}, b = phi_{2,2}, c = phi_{3,1} unit vectors (the other basis vectors only enter
through |Ga|^2 = sum_j |a^* G phi_{y,j}|^2).  Analytic candidate (a = e3, b, c tilted by
p = g3/(1+g3)^2 towards e1, anti-aligned):  R* = g3^3 (2 + g3) / (1 + g3)^2  (any g2 <= g1 = 1).
This script minimizes R numerically (random starts, BFGS on unnormalized complex vectors)
and compares with R*, with 2 g3^3, and with the track's soft (LM) table value.
"""
import json
import sys

import numpy as np
from scipy.optimize import minimize


def R(x, g):
    v = x[:9] + 1j * x[9:]
    a, b, c = (v[3 * i:3 * i + 3] / np.linalg.norm(v[3 * i:3 * i + 3]) for i in range(3))
    Ga = g * a
    return (2 * np.vdot(Ga, Ga).real - abs(np.vdot(a, g * b)) ** 2 - abs(np.vdot(a, g * c)) ** 2
            + abs(np.vdot(b, g * c)) ** 2)


def hard_min(g, starts=200, seed=0):
    rng = np.random.default_rng(seed)
    best = np.inf
    for _ in range(starts):
        r = minimize(R, rng.normal(size=18), args=(g,), method='BFGS', options={'gtol': 1e-16, 'maxiter': 4000})
        r = minimize(R, r.x, args=(g,), method='Nelder-Mead',
                     options={'xatol': 1e-14, 'fatol': 1e-24, 'maxiter': 20000}) if r.fun < 10 * best else r
        best = min(best, r.fun)
    return best


if __name__ == '__main__':
    out = {}
    for g2, g3 in [(1.0, 1 / 900), ((29 / 30) ** 2, 1 / 900), (1.0, 1 / 676), (1.0, 1 / 100), (1.0, 1 / 16)]:
        g = np.array([1.0, g2, g3])
        hm = hard_min(g, starts=int(sys.argv[1]) if len(sys.argv) > 1 else 60)
        an = g3 ** 3 * (2 + g3) / (1 + g3) ** 2
        out[f'{g2:.6f},{g3:.8f}'] = {'hard_min_numeric': hm, 'analytic_candidate': an, 'two_g3_cubed': 2 * g3 ** 3,
                                     'ratio_numeric_over_analytic': hm / an, 'ratio_analytic_over_2g3^3': an / (2 * g3 ** 3)}
        print(f'g=(1,{g2:.6f},{g3:.6g}): hard min {hm:.10e}  analytic {an:.10e}  2g3^3 {2*g3**3:.10e}  '
              f'num/an {hm/an:.8f}  an/2g3^3 {an/(2*g3**3):.6f}', flush=True)
    json.dump(out, open(sys.argv[2] if len(sys.argv) > 2 else 'core18_hard_min.json', 'w'), indent=1)
