#!/usr/bin/env python3
"""Refine the best core-22 (or other) near-solution from realize.py with long LM runs at several bounds,
and track residual vs G condition number.  usage: refine22.py realize.json core Ts(csv) nfev out.json"""
import json
import sys

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import realize as R


def main():
    rj, k, Ts, nfev, out = sys.argv[1:6]
    data = json.load(open(rj))[k]
    state = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax/results/cegar_P4B11_state.json'
    core = json.load(open(state))['cores'][int(k)]
    edges = (np.array([3 * u[0] + u[1] for u, v in core]), np.array([3 * v[0] + v[1] for u, v in core]))
    x = np.array(min(data, key=lambda r: r['best_res'])['x'])
    P = 4
    res = []
    for T in [float(t) for t in Ts.split(',')]:
        n = len(x)
        lo = np.full(n, -np.inf); hi = np.full(n, np.inf)
        lo[18 * P:] = -T; hi[18 * P:] = T
        x0 = x.copy(); x0[18 * P:] = np.clip(x0[18 * P:], -T + 1e-9, T - 1e-9)
        r = least_squares(R.residuals, x0, bounds=(lo, hi), args=(P, edges), method='trf', xtol=1e-15,
                          ftol=1e-15, gtol=1e-15, max_nfev=int(nfev))
        x = r.x
        Us, g = R.unpack(x, P)
        row = {'T': T, 'res': float(np.linalg.norm(r.fun)), 'condG': float(g.max() / g.min()), 't': x[18 * P:].tolist(),
               'min_ray_sep': float(R.min_ray_sep(Us, P)), 'nfev': int(r.nfev), 'status': int(r.status)}
        print(row, flush=True)
        res.append(row)
        with open(out, 'w') as f:
            json.dump({'rows': res, 'x': x.tolist()}, f)


if __name__ == '__main__':
    main()
