#!/usr/bin/env python3
"""C5 independent check, part 4 (NUMERICAL, own method): an independent realizer.

Different formulation, parametrization and solver from region_real:
  * Alice bases are exact unitaries U_x = expm(i H_x) (H_x Hermitian, 9 real parameters), so
    orthonormality holds identically; residuals are only the G-adjacency values (re, im);
  * the state uses a different map of the closed region: s2 = 1/2 + sin^2(w1)/2,
    lo = max(1 - s2, h), s3 = lo + (s2 - lo) sin^2(w2)  (s1 = 1, h = 1/(2m));
  * solver: scipy least_squares 'trf' with a 3-point finite-difference Jacobian.
Run on the four test_real2 patterns (m = 13) and on the 8-edge core (m = 13, 15).  Single process.
"""
import json
import os
import sys
import time

for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np  # noqa: E402
from scipy.linalg import expm  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
CASES = {
    'eight_edge': ([((0, 1), (1, 1)), ((0, 1), (2, 1)), ((0, 2), (2, 0)), ((0, 2), (2, 1)),
                    ((1, 0), (2, 0)), ((1, 0), (2, 2)), ((1, 1), (2, 1)), ((1, 1), (2, 2))], 3),
    'matching': ([((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2))], 2),
    'path5': ([((0, 0), (1, 0)), ((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (1, 1)), ((0, 2), (1, 2))], 2),
    'triangle': ([((0, 0), (1, 0)), ((1, 0), (2, 0)), ((0, 0), (2, 0))], 3),
}


def herm(p):
    H = np.zeros((3, 3), complex)
    H[np.diag_indices(3)] = p[:3]
    iu = np.triu_indices(3, 1)
    H[iu] = p[3:6] + 1j * p[6:9]
    H[(iu[1], iu[0])] = p[3:6] - 1j * p[6:9]
    return H


def state(w, m):
    h = 1.0 / (2 * m)
    s2 = 0.5 + 0.5 * np.sin(w[0]) ** 2
    lo = max(1.0 - s2, h)
    s3 = lo + (s2 - lo) * np.sin(w[1]) ** 2
    return np.array([1.0, s2, s3])


def unitaries(x, P):
    return [expm(1j * herm(x[9 * k:9 * k + 9])) for k in range(P)]


def resid(x, E, P, m):
    U = unitaries(x, P)
    s = state(x[9 * P:], m)
    g = s * s
    r = []
    for (a, i), (b, j) in E:
        val = np.vdot(U[a][:, i], g * U[b][:, j])
        r += [val.real, val.imag]
    return np.array(r)


def run(E, P, m, starts, seed, nfev=3000):
    rng = np.random.default_rng(seed)
    best = None
    res_all = []
    for k in range(starts):
        x0 = np.concatenate([rng.normal(scale=1.5, size=9 * P), rng.uniform(0, np.pi, size=2)])
        r = least_squares(resid, x0, args=(E, P, m), method='trf', jac='3-point', xtol=1e-15, ftol=1e-15,
                          gtol=1e-15, max_nfev=nfev)
        c = float(np.sum(resid(r.x, E, P, m) ** 2))
        s = state(r.x[9 * P:], m)
        tri = s[1] + s[2] - 1.0
        bnd = s[2] - 1.0 / (2 * m)
        U = unitaries(r.x, P)
        dmin = min(1 - abs(np.vdot(U[a][:, i], U[b][:, j])) ** 2
                   for a in range(P) for b in range(a + 1, P) for i in range(3) for j in range(3))
        unit_err = max(float(np.max(np.abs(Uk.conj().T @ Uk - np.eye(3)))) for Uk in U)
        rec = dict(cost=c, s=s.tolist(), tri=float(tri), bnd=float(bnd), dmin=float(dmin), unit_err=unit_err)
        res_all.append(rec)
        if best is None or c < best['cost']:
            best = rec
    return best, res_all


def main():
    out = {}
    t0 = time.time()
    for name in ('matching', 'path5', 'triangle'):
        E, P = CASES[name]
        best, allr = run(E, P, 13, 12, 11)
        n_int = sum(1 for r in allr if r['cost'] < 1e-20 and r['tri'] > 1e-8)
        out[name] = dict(best=best, interior_realizations=n_int, of=len(allr),
                         min_dmin_among_realizations=min([r['dmin'] for r in allr if r['cost'] < 1e-20] or [None]))
        print(name, json.dumps(out[name]), f'{time.time()-t0:.0f}s', flush=True)
    E, P = CASES['eight_edge']
    for m in (13, 15):
        best, allr = run(E, P, m, 40, 100 + m, nfev=6000)
        costs = sorted(r['cost'] for r in allr)
        out[f'eight_edge_m{m}'] = dict(best=best, lowest5=costs[:5],
                                       n_subtol=sum(1 for c in costs if c < 1e-20))
        print(f'eight_edge m={m}', json.dumps(out[f'eight_edge_m{m}']), f'{time.time()-t0:.0f}s', flush=True)
        json.dump(out, open(os.path.join(HERE, 'results_my_realizer.json'), 'w'), indent=1)
    json.dump(out, open(os.path.join(HERE, 'results_my_realizer.json'), 'w'), indent=1)
    print('done', time.time() - t0)


if __name__ == '__main__':
    main()
