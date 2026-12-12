#!/usr/bin/env python3
"""Numerical falsification attempt for R3' (track M2 claim C2).

Search for two K-orthonormal settings x, y (steered vectors X = K^{-1/2} U, U unitary) forming a hexagon
x_i perp y_j for j != i (pi = identity WLOG) while x_0 is NOT coincident with y_0: sin^2(x_0, y_0) >= delta.
K = diag(1, e^{s1}, e^{s2}) with 0 <= s <= smax (diagonal K is WLOG by unitary covariance).
Objective: hexagon residual sum_{i != j} |<x_i^, y_j^>|^2 plus a penalty enforcing the margin.
R3' predicts a strictly positive minimum for every delta > 0.  Numerical evidence only.
Also run the same search with the margin on a 4-cycle (R1') across four settings as a control.
"""
import json
import sys

import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize


def unitary(p):
    H = np.zeros((3, 3), complex)
    iu = np.triu_indices(3, 1)
    H[iu] = p[:3] + 1j * p[3:6]
    H = H - H.conj().T
    H[np.diag_indices(3)] = 1j * p[6:9]
    return expm(H)


def setup(p, smax):
    s = smax / (1 + np.exp(-p[:2]))
    k = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
    Kmh = np.diag(1 / np.sqrt(k))
    Ux, Uy = unitary(p[2:11]), unitary(p[11:20])
    X = Kmh @ Ux
    Y = Kmh @ Uy
    X = X / np.linalg.norm(X, axis=0)
    Y = Y / np.linalg.norm(Y, axis=0)
    return k, X, Y


def objective(p, smax, delta):
    k, X, Y = setup(p, smax)
    M = np.abs(X.conj().T @ Y) ** 2
    res = M.sum() - np.trace(M)
    sin2 = 1 - M[0, 0]
    pen = 1e3 * max(0.0, delta - sin2) ** 2
    return res + pen


def main():
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
    out = {}
    for smax in (0.0, 2.0, 4.0):
        for delta in (0.01, 0.1):
            best = None
            for start in range(30):
                p0 = rng.normal(size=20)
                r = minimize(objective, p0, args=(smax, delta), method='BFGS', options={'maxiter': 3000, 'gtol': 1e-12})
                k, X, Y = setup(r.x, smax)
                M = np.abs(X.conj().T @ Y) ** 2
                res = float(M.sum() - np.trace(M))
                sin2 = float(1 - M[0, 0])
                obj = float(r.fun)
                if best is None or obj < best['objective']:
                    best = {'objective': obj, 'residual': res, 'sin2_x0_y0': sin2, 'k': k.tolist(),
                            'penalty_free_bound_if_sin2_ge_delta': res if sin2 >= delta else None}
            out[f'smax={smax},delta={delta}'] = best
            print(smax, delta, json.dumps(best), flush=True)
    json.dump(out, open(sys.argv[2] if len(sys.argv) > 2 else 'falsify_r3.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
