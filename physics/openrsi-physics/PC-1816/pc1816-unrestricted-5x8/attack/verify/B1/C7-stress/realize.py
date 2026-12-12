#!/usr/bin/env python3
"""Independent numerical realizability probe for G-adjacency cores (C7 stress test).

phi picture: settings are unitaries U_x (columns = outcomes), G = diag(1, e^t1, e^t2) PD;
edge (x,i)-(y,j): U_x[:,i]^* G U_y[:,j] = 0.  Residual: G-normalised overlap (Re, Im).
Unitaries from QR of a free complex 3x3 matrix (over-parametrised, gauge-free for trf).
Bounds |t_k| <= T.  For each T: many random starts with scipy least_squares (trf).
Reports min residual norm per T, the G condition number at the optimum, and the minimum
ray separation (1 - |<u,v>|) between distinct vertices (to flag coincident rays).

usage: realize.py STATE cores(csv) Ts(csv) starts seed out.json
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import least_squares


def unitary(z):
    M = z[:9].reshape(3, 3) + 1j * z[9:18].reshape(3, 3)
    Q, R = np.linalg.qr(M)
    d = np.diag(R)
    ph = d / np.abs(d)
    return Q * ph  # fix QR sign ambiguity smoothly


def unpack(p, P):
    Us = [unitary(p[18 * x:18 * x + 18]) for x in range(P)]
    t = p[18 * P:18 * P + 2]
    g = np.array([1.0, np.exp(t[0]), np.exp(t[1])])
    return Us, g


def residuals(p, P, edges):
    Z = p[:18 * P].reshape(P, 18)
    M = Z[:, :9].reshape(P, 3, 3) + 1j * Z[:, 9:].reshape(P, 3, 3)
    Q, R = np.linalg.qr(M)
    d = np.diagonal(R, axis1=1, axis2=2)
    Q = Q * (d / np.abs(d))[:, None, :]
    V = np.concatenate(list(Q), axis=1)          # 3 x 3P, column 3x+i
    t = p[18 * P:18 * P + 2]
    g = np.array([1.0, np.exp(t[0]), np.exp(t[1])])
    Gm = V.conj().T @ (g[:, None] * V)
    nr = np.sqrt(np.real(np.diag(Gm)))
    Zn = Gm / np.outer(nr, nr)
    I, J = edges
    z = Zn[I, J]
    return np.concatenate([z.real, z.imag])


def min_ray_sep(Us, P):
    vs = [(x, i, Us[x][:, i]) for x in range(P) for i in range(3)]
    best = 9.0
    for a in range(len(vs)):
        for b in range(a + 1, len(vs)):
            if vs[a][0] == vs[b][0]:
                continue
            best = min(best, 1 - abs(np.vdot(vs[a][2], vs[b][2])))
    return best


def run(core, P, T, starts, rng):
    edges = (np.array([3 * u[0] + u[1] for u, v in core]), np.array([3 * v[0] + v[1] for u, v in core]))
    n = 18 * P + 2
    lo = np.full(n, -np.inf)
    hi = np.full(n, np.inf)
    lo[18 * P:] = -T
    hi[18 * P:] = T
    best = None
    for s in range(starts):
        p0 = rng.normal(size=n)
        p0[18 * P:] = rng.uniform(-T, T, size=2) * 0.9
        try:
            r = least_squares(residuals, p0, bounds=(lo, hi), args=(P, edges), method='trf',
                              xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=1500)
        except Exception:
            continue
        val = float(np.linalg.norm(r.fun))
        if best is None or val < best[0]:
            best = (val, r.x.copy())
    val, x = best
    Us, g = unpack(x, P)
    return {'T': T, 'best_res': val, 'g': g.tolist(), 'condG': float(g.max() / g.min()),
            'at_bound': bool(np.any(np.abs(x[18 * P:]) > T - 1e-6)), 'min_ray_sep': float(min_ray_sep(Us, P)),
            'x': x.tolist()}


def main():
    state, cs, Ts, starts, seed, out = sys.argv[1:7]
    cores = json.load(open(state))['cores']
    rng = np.random.default_rng(int(seed))
    res = {}
    for k in [int(c) for c in cs.split(',')]:
        res[k] = []
        for T in [float(t) for t in Ts.split(',')]:
            t0 = time.time()
            r = run(cores[k], 4, T, int(starts), rng)
            r['secs'] = round(time.time() - t0, 1)
            res[k].append(r)
            print(f'core {k} T={T}: best_res={r["best_res"]:.3e} condG={r["condG"]:.3g} at_bound={r["at_bound"]} '
                  f'min_ray_sep={r["min_ray_sep"]:.3g} ({r["secs"]}s)', flush=True)
            with open(out, 'w') as f:
                json.dump(res, f)


if __name__ == '__main__':
    main()
