#!/usr/bin/env python3
"""Independent numerical realizability probe for G-adjacency edge sets (C8 stress test).

Model (as in nonmax/README.md and check_certificates.py): unitary bases U_x (columns phi_{x,i}),
G = diag(1, e^t1, e^t2) positive definite; an edge (x,i)-(y,j) requires phi_{x,i}^* G phi_{y,j} = 0.
Coincident rays are allowed (no distinct-ray constraint).  Written from scratch (does not use
real3.py).  Residual per edge: the G-cosine  phi_u^* G phi_v / sqrt(phi_u^*G phi_u phi_v^*G phi_v).
t is mapped through T*tanh(tau) so |t_i| <= T (G eigenvalue ratio <= e^(2T)).

usage: realize.py OUT.json TAG=STATE_JSON[:idx,idx,...] ... [--starts 12] [--T 6] [--workers 2]
       [--deletions]   (also probe every one-edge-deleted subgraph: positive control)
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import least_squares


def setup(edges):
    parts = sorted({u[0] for e in edges for u in e})
    pm = {p: k for k, p in enumerate(parts)}
    U = np.array([[pm[e[0][0]], e[0][1]] for e in edges])
    V = np.array([[pm[e[1][0]], e[1][1]] for e in edges])
    return len(parts), U, V


def residuals_batch(Pm, Pc, U, V, T):
    """Pm: (B, n) parameters -> (B, 2E) residuals."""
    B = Pm.shape[0]
    vec = Pm[:, :12 * Pc].reshape(B, Pc, 2, 2, 3)          # (B, Pc, {a,w}, {re,im}, 3)
    a = vec[:, :, 0, 0] + 1j * vec[:, :, 0, 1]
    w = vec[:, :, 1, 0] + 1j * vec[:, :, 1, 1]
    f0 = a / np.linalg.norm(a, axis=-1, keepdims=True)
    w = w - np.sum(f0.conj() * w, axis=-1, keepdims=True) * f0
    f1 = w / np.linalg.norm(w, axis=-1, keepdims=True)
    f2 = np.conj(np.cross(f0, f1))
    Phi = np.stack([f0, f1, f2], axis=2)                      # (B, Pc, 3 outcomes, 3 coords)
    t = T * np.tanh(Pm[:, 12 * Pc:12 * Pc + 2])
    g = np.concatenate([np.ones((B, 1)), np.exp(t)], axis=1)  # (B, 3)
    pu = Phi[:, U[:, 0], U[:, 1], :]                          # (B, E, 3)
    pv = Phi[:, V[:, 0], V[:, 1], :]
    num = np.sum(pu.conj() * g[:, None, :] * pv, axis=-1)
    nu = np.sum(np.abs(pu) ** 2 * g[:, None, :], axis=-1)
    nv = np.sum(np.abs(pv) ** 2 * g[:, None, :], axis=-1)
    r = num / np.sqrt(nu * nv)
    out = np.concatenate([r.real, r.imag], axis=1)
    pad = Pm.shape[1] - out.shape[1]
    if pad > 0:  # MINPACK LM needs m >= n: pad with constant zero residuals (no effect on the norm)
        out = np.concatenate([out, np.zeros((B, pad))], axis=1)
    return out


def probe(edges, starts, T, seed=0, max_nfev=400):
    Pc, U, V = setup(edges)
    n = 12 * Pc + 2
    rng = np.random.default_rng(seed)
    best = None
    for s in range(starts):
        p0 = rng.normal(size=n)
        p0[12 * Pc:] = rng.uniform(-1.5, 1.5, size=2)

        def fun(p):
            return residuals_batch(p[None, :], Pc, U, V, T)[0]

        def jac(p):
            h = 1e-7
            Pm = np.repeat(p[None, :], n + 1, axis=0)
            Pm[1:] += h * np.eye(n)
            R = residuals_batch(Pm, Pc, U, V, T)
            return ((R[1:] - R[0]) / h).T

        try:
            res = least_squares(fun, p0, jac=jac, method='lm', max_nfev=max_nfev, xtol=1e-15, ftol=1e-15,
                                gtol=1e-15)
        except Exception as ex:
            print('start failed:', repr(ex), flush=True)
            continue
        val = float(np.linalg.norm(res.fun))
        t = T * np.tanh(res.x[12 * Pc:])
        g = np.concatenate([[1.0], np.exp(t)])
        cond = float(g.max() / g.min())
        if best is None or val < best['resid']:
            # ray distinctness of the best point: min over vertex pairs of 1-|<phi_u,phi_v>|^2
            vec = res.x[:12 * Pc].reshape(Pc, 2, 2, 3)
            a = vec[:, 0, 0] + 1j * vec[:, 0, 1]
            w = vec[:, 1, 0] + 1j * vec[:, 1, 1]
            f0 = a / np.linalg.norm(a, axis=-1, keepdims=True)
            w = w - np.sum(f0.conj() * w, axis=-1, keepdims=True) * f0
            f1 = w / np.linalg.norm(w, axis=-1, keepdims=True)
            f2 = np.conj(np.cross(f0, f1))
            F = np.stack([f0, f1, f2], axis=1).reshape(3 * Pc, 3)
            ov = np.abs(F.conj() @ F.T) ** 2
            np.fill_diagonal(ov, 0.0)
            best = {'resid': val, 'min_ray_sep': float(1.0 - ov.max()), 'max_abs': float(np.max(np.abs(res.fun))), 'G_eigs': g.tolist(),
                    'G_cond': cond, 't': t.tolist(), 'start': s, 'x': res.x.tolist()}
    return best


def job(args):
    label, edges, starts, T, nfev = args
    t0 = time.time()
    b = probe(edges, starts, T, max_nfev=nfev)
    b['label'] = label
    b['n_edges'] = len(edges)
    b['secs'] = round(time.time() - t0, 2)
    return b


def main():
    argv = sys.argv[1:]
    out = argv[0]
    starts, T, workers, dels, nfev = 12, 6.0, 2, False, 400
    specs = []
    i = 1
    while i < len(argv):
        x = argv[i]
        if x == '--starts':
            starts = int(argv[i + 1]); i += 2; continue
        if x == '--T':
            T = float(argv[i + 1]); i += 2; continue
        if x == '--workers':
            workers = int(argv[i + 1]); i += 2; continue
        if x == '--nfev':
            nfev = int(argv[i + 1]); i += 2; continue
        if x == '--deletions':
            dels = True; i += 1; continue
        specs.append(x); i += 1
    jobs = []
    for sp in specs:
        tag, rest = sp.split('=', 1)
        path, _, idxs = rest.partition(':')
        cores = json.load(open(path))['cores']
        sel = [int(k) for k in idxs.split(',')] if idxs else range(len(cores))
        for k in sel:
            C = cores[k]
            if dels:
                for d in range(len(C)):
                    jobs.append((f'{tag}[{k}]-e{d}', [e for j, e in enumerate(C) if j != d], starts, T, nfev))
            else:
                jobs.append((f'{tag}[{k}]', C, starts, T, nfev))
    from multiprocessing import get_context
    results = []
    with get_context('spawn').Pool(workers) as pool:
        for b in pool.imap(job, jobs):
            results.append(b)
            print(f"{b['label']:>14s} E={b['n_edges']:2d} resid={b['resid']:.3e} max={b['max_abs']:.2e} "
                  f"cond={b['G_cond']:.3g} raysep={b['min_ray_sep']:.2e} ({b['secs']}s)", flush=True)
            with open(out, 'w') as f:
                json.dump({'starts': starts, 'T': T, 'nfev': nfev, 'results': results}, f, indent=1)


if __name__ == '__main__':
    main()
