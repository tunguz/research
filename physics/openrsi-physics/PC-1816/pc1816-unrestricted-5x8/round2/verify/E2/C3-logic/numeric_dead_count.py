#!/usr/bin/env python3
"""Numerical cross-check (not exact) for the six gauss2 orbits of claim C3:
for every one of the 243 Alice words, decide whether I lies in
sum_x PSD(a_x^perp) with a formulation different from the track's:
  dual  v = min tr H  s.t.  B_x^dag H B_x >= 0 (2x2 LMIs),  -I <= H <= I
  (spectral box instead of the track's entrywise box; CVXPY + Clarabel);
  dead iff v < -1e-6.  For the certified word also the primal distance
  min ||I - sum_x B_x X_x B_x^dag||_F over X_x >= 0, with rays u and with
  the steered rays conj(u) (must agree at G = I).
Exact library rebuilt independently (indep_verify_gauss2_dead.exact_gauss2).
Single process.  Writes numeric_dead_count.json."""
import itertools
import json
import os
import sys

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np  # noqa: E402
import cvxpy as cp  # noqa: E402
from indep_verify_gauss2_dead import exact_gauss2  # noqa: E402

SIX = [(1, 9, 23, 37, 39), (1, 39, 45, 63, 68), (3, 9, 17, 19, 23), (3, 9, 17, 19, 24),
       (3, 15, 35, 38, 62), (3, 15, 36, 37, 62)]
CLAIMED = {(1, 9, 23, 37, 39): 15, (1, 39, 45, 63, 68): 11, (3, 9, 17, 19, 23): 16,
           (3, 9, 17, 19, 24): 15, (3, 15, 35, 38, 62): 14, (3, 15, 36, 37, 62): 11}
CERT_WORD = {(1, 9, 23, 37, 39): (0, 1, 0, 0, 1), (1, 39, 45, 63, 68): (2, 0, 2, 0, 1),
             (3, 9, 17, 19, 23): (2, 2, 2, 1, 2), (3, 9, 17, 19, 24): (2, 2, 2, 1, 2),
             (3, 15, 35, 38, 62): (1, 1, 0, 1, 2), (3, 15, 36, 37, 62): (2, 2, 2, 2, 1)}


def tocomplex(r):
    v = np.array([complex(float(c[0]), float(c[1])) for c in r])
    return v / np.linalg.norm(v)


def plane(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def dual(rays):
    H = cp.Variable((3, 3), hermitian=True)
    cons = [H << np.eye(3), H >> -np.eye(3)]
    for a in rays:
        U = plane(a)
        cons.append(U.conj().T @ H @ U >> 0)
    p = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    p.solve(solver=cp.CLARABEL)
    return p.value, p.status


def primal_dist(rays):
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in rays]
    S = 0
    for a, X in zip(rays, Xs):
        U = plane(a)
        S = S + U @ X @ U.conj().T
    p = cp.Problem(cp.Minimize(cp.norm(np.eye(3) - S, 'fro')), [X >> 0 for X in Xs])
    p.solve(solver=cp.CLARABEL)
    return p.value, p.status


def main():
    rays_e, bases = exact_gauss2()
    R = [tocomplex(r) for r in rays_e]
    out = []
    for idx in SIX:
        dead = []
        statuses = set()
        cache = {}
        for w in itertools.product(range(3), repeat=5):
            key = frozenset(bases[idx[x]][w[x]] for x in range(5))
            if key not in cache:
                cache[key] = dual([R[i] for i in key])
            v, st = cache[key]
            statuses.add(st)
            if v < -1e-6:
                dead.append((w, v))
        cw = CERT_WORD[idx]
        rw = [R[bases[idx[x]][cw[x]]] for x in range(5)]
        d_u = primal_dist(rw)
        d_c = primal_dist([np.conj(a) for a in rw])
        rec = {'idx': list(idx), 'n_dead_numeric': len(dead), 'claimed_n_dead': CLAIMED[idx],
               'certified_word_dead_numeric': any(tuple(w) == cw for w, _ in dead),
               'max_dead_value': max(v for _, v in dead), 'min_dead_value': min(v for _, v in dead),
               'statuses': sorted(statuses), 'primal_dist_cert_word_u': d_u, 'primal_dist_cert_word_conj': d_c}
        print(rec, flush=True)
        out.append(rec)
    json.dump(out, open(os.path.join(HERE, 'numeric_dead_count.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
