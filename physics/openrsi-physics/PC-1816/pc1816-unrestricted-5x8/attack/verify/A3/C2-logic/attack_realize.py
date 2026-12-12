#!/usr/bin/env python3
"""Adversarial numerical test of exact cores (audit of claim C2).

Tries to REALIZE an exact core with globally distinct rays and a non-degenerate metric:
  unknowns: unitary U_x per used setting (QR of a free complex 3x3, phases fixed),
            G = diag(1, e^t1, e^t2), |t| <= TB  (any PD metric is WLOG diagonal)
  residuals: phi_u^* G phi_v for every edge (G-adjacency), plus a distinctness barrier
            w * max(0, |phi_u^* phi_v|^2 - (1 - delta)) over all cross-setting ray pairs.
A start with edge residual^2 < 1e-24, min cross-setting ray distance (1 - |<phi_u,phi_v>|^2)
>= delta/2 and cond(G) <= e^(2 TB) would contradict the exact label.
Numerical, finite budget: a negative result is only a negative search.
"""
import json
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import least_squares

TB = 5.0


def setup(core):
    parts = sorted({u[0] for e in core for u in e})
    pi = {x: k for k, x in enumerate(parts)}
    E = np.array([[pi[u[0]], u[1], pi[v[0]], v[1]] for u, v in core])
    pairs = [(a, b) for a in range(len(parts)) for b in range(a + 1, len(parts))]
    return len(parts), E, pairs


def unpack(Z, Pc):
    B = Z.shape[0]
    M = (Z[:, :9 * Pc] + 1j * Z[:, 9 * Pc:18 * Pc]).reshape(B, Pc, 3, 3)
    Q, R = np.linalg.qr(M)
    d = np.diagonal(R, axis1=-2, axis2=-1)
    ph = d / np.abs(d)
    U = Q * ph[:, :, None, :]
    t = Z[:, 18 * Pc:18 * Pc + 2]
    g = np.concatenate([np.ones((B, 1)), np.exp(t)], axis=1)
    return U, g


def resid_batch(Z, Pc, E, pairs, delta, w):
    U, g = unpack(Z, Pc)
    Ut = np.swapaxes(U, -1, -2)          # (B, Pc, column i, component)
    pu = Ut[:, E[:, 0], E[:, 1], :]      # (B, nE, 3)
    pv = Ut[:, E[:, 2], E[:, 3], :]
    val = np.sum(np.conj(pu) * g[:, None, :] * pv, axis=-1)
    out = [val.real, val.imag]
    if delta > 0 and pairs:
        ov = []
        for a, b in pairs:
            ov.append((np.abs(np.conj(np.swapaxes(U[:, a], -1, -2)) @ U[:, b]) ** 2).reshape(Z.shape[0], 9))
        ov = np.concatenate(ov, axis=1)
        out.append(w * np.maximum(0.0, ov - (1 - delta)))
    return np.concatenate(out, axis=1)


def diag_info(z, Pc, E, pairs):
    U, g = unpack(z[None, :], Pc)
    r = resid_batch(z[None, :], Pc, E, pairs, 0, 0)[0]
    dmin = 1.0
    for a, b in pairs:
        ov = np.abs(np.conj(U[0, a]).T @ U[0, b]) ** 2
        dmin = min(dmin, float(1 - ov.max()))
    return float(r @ r), dmin, float(g[0].max() / g[0].min())


def one(args):
    core, seed, delta, w, nfev = args
    Pc, E, pairs = setup(core)
    n = 18 * Pc + 2
    rng = np.random.default_rng(seed)
    z0 = np.concatenate([rng.normal(size=18 * Pc), rng.uniform(-2, 2, size=2)])
    lb = np.full(n, -np.inf)
    ub = np.full(n, np.inf)
    lb[-2:], ub[-2:] = -TB, TB
    h = 1e-7

    def f(z):
        return resid_batch(z[None, :], Pc, E, pairs, delta, w)[0]

    def jac(z):
        Z = np.repeat(z[None, :], n + 1, axis=0)
        Z[1:] += h * np.eye(n)
        R = resid_batch(Z, Pc, E, pairs, delta, w)
        return (R[1:] - R[0]).T / h

    try:
        sol = least_squares(f, z0, jac=jac, bounds=(lb, ub), method='trf', max_nfev=nfev,
                            xtol=1e-15, ftol=1e-15, gtol=1e-15)
        r2, dmin, cond = diag_info(sol.x, Pc, E, pairs)
        return r2, dmin, cond
    except Exception as ex:  # noqa: BLE001
        return np.inf, -1.0, -1.0


if __name__ == '__main__':
    state = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    starts = int(sys.argv[3])
    budget_s = float(sys.argv[4])
    info = state['core_info']
    ex = [i for i, I in enumerate(info) if I['kind'] == 'exact']
    coin = [i for i in ex if info[i].get('exact_coincident')]
    dist = [i for i in ex if not info[i].get('exact_coincident')]
    three = [i for i in ex if info[i]['settings_used'] == 3]
    rng = np.random.default_rng(12345)
    sample = [int(i) for i in dict.fromkeys(three + coin[:6] + [int(j) for j in rng.choice(dist, 14, replace=False)])]
    rows = []
    T0 = time.time()
    with Pool(2) as pool:
        for idx in sample:
            if time.time() - T0 > budget_s:
                break
            C = state['cores'][idx]
            t0 = time.time()
            plain = pool.map(one, [(C, 1000 * idx + s, 0.0, 0.0, 400) for s in range(starts)])
            barr = pool.map(one, [(C, 1000 * idx + 500 + s, 0.05, 1.0, 400) for s in range(starts)])
            best_plain = min(plain, key=lambda r: r[0])
            ok_b = [r for r in barr if r[1] >= 0.025]
            best_barr = min(ok_b, key=lambda r: r[0]) if ok_b else None
            row = {'core': idx, 'settings': info[idx]['settings_used'], 'n_edges': info[idx]['n_edges'],
                   'exact_coincident': info[idx].get('exact_coincident'),
                   'rule': (info[idx].get('certificate') or {}).get('rule'),
                   'plain_best': {'res2': best_plain[0], 'dmin': best_plain[1], 'condG': best_plain[2]},
                   'plain_n_res_below_1e-20': sum(r[0] < 1e-20 for r in plain),
                   'plain_min_dmin_among_res_below_1e-20': min([r[1] for r in plain if r[0] < 1e-20] or [None]) if any(r[0] < 1e-20 for r in plain) else None,
                   'plain_max_dmin_among_res_below_1e-20': max([r[1] for r in plain if r[0] < 1e-20]) if any(r[0] < 1e-20 for r in plain) else None,
                   'barrier_best_with_dmin_ge_0.025': None if best_barr is None else
                   {'res2': best_barr[0], 'dmin': best_barr[1], 'condG': best_barr[2]},
                   'barrier_n_with_dmin_ge_0.025': len(ok_b),
                   'time_s': time.time() - t0}
            rows.append(row)
            print(json.dumps(row), flush=True)
            json.dump({'TB': TB, 'starts_each': starts, 'rows': rows}, open(out, 'w'), indent=1)
    print('done', time.time() - T0, flush=True)
