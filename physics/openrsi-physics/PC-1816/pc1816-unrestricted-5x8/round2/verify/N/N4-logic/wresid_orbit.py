#!/usr/bin/env python3
"""Residual check of a numerical point of W (own formulation): fix a diagonal G,
solve, for EVERY word separately, the decomposition G = sum_x B_x X_x B_x^dag
with X_x >= 0 maximizing the smallest eigenvalue margin s (X_x >= s I allowed
to go negative), and report the worst word margin and the worst equality residual
recomputed in numpy.  margin >= 0 (up to solver tolerance) for all words means G
is numerically in W.  NUMERICAL.
Usage: python wresid_orbit.py e57 1,4,11,12,16,17 g0,g1,g2 out.json"""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
import cvxpy as cp  # noqa: E402

sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import library_sweep as LS  # noqa: E402


def perp_basis(a):
    a = a / np.linalg.norm(a)
    _, _, vh = np.linalg.svd(a.reshape(1, 3).conj())
    return vh[1:].conj().T


def main():
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    gd = [float(t) for t in sys.argv[3].split(',')]
    G = np.diag(gd).astype(complex)
    rays = LS.library(lib)
    bases = LS.bases_of(rays)
    alice = [[np.array(rays[k]) for k in bases[b]] for b in idx]
    m = len(alice)
    Bs = {(x, o): perp_basis(alice[x][o]) for x in range(m) for o in range(3)}
    worst = (np.inf, None)
    worst_res = 0.0
    nneg = 0
    ntight = 0
    t0 = time.time()
    for w in itertools.product(range(3), repeat=m):
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in range(m)]
        s = cp.Variable()
        expr = sum(Bs[(x, w[x])] @ Xs[x] @ Bs[(x, w[x])].conj().T for x in range(m))
        cons = [expr == G] + [X - s * np.eye(2) >> 0 for X in Xs]
        pr = cp.Problem(cp.Maximize(s), cons + [s <= 1])
        pr.solve(solver=cp.CLARABEL)
        if pr.status not in ('optimal', 'optimal_inaccurate'):
            sv = -np.inf
        else:
            sv = float(s.value)
            M = sum(Bs[(x, w[x])] @ Xs[x].value @ Bs[(x, w[x])].conj().T for x in range(m))
            worst_res = max(worst_res, float(np.abs(M - G).max()))
        if sv < -1e-7:
            nneg += 1
        elif sv < 1e-6:
            ntight += 1
        if sv < worst[0]:
            worst = (sv, list(w))
    res = {'lib': lib, 'idx': idx, 'G_diag': gd, 'worst_word_margin': worst[0], 'worst_word': worst[1],
           'n_words_margin_below_-1e-7': nneg, 'n_words_tight_margin_within_1e-6_of_0': ntight, 'max_equality_residual': worst_res, 'time': round(time.time() - t0, 1)}
    json.dump(res, open(sys.argv[4], 'w'), indent=1)
    print(json.dumps(res), flush=True)


if __name__ == '__main__':
    main()
