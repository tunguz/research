#!/usr/bin/env python3
"""Exploration: tight words of a W point (margin ~ 0), and the rays/special lines
involved.  NUMERICAL.  Usage: python tight_words.py e57 1,4,11,12,16,17 g0,g1,g2 out.json"""
import itertools
import json
import os
import sys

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
    rayid = [[bases[b][o] for o in range(3)] for b in idx]
    m = len(alice)
    Bs = {(x, o): perp_basis(alice[x][o]) for x in range(m) for o in range(3)}
    out = []
    for w in itertools.product(range(3), repeat=m):
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in range(m)]
        s = cp.Variable()
        expr = sum(Bs[(x, w[x])] @ Xs[x] @ Bs[(x, w[x])].conj().T for x in range(m))
        pr = cp.Problem(cp.Maximize(s), [expr == G, s <= 1] + [X - s * np.eye(2) >> 0 for X in Xs])
        pr.solve(solver=cp.CLARABEL)
        if s.value is None or s.value < 1e-6:
            # distinct rays in the word and pairwise orthogonality pattern
            rs = [alice[x][w[x]] / np.linalg.norm(alice[x][w[x]]) for x in range(m)]
            ids = [rayid[x][w[x]] for x in range(m)]
            ov = [[round(abs(np.vdot(a, b)) ** 2, 4) for b in rs] for a in rs]
            out.append({'word': list(w), 'margin': None if s.value is None else float(s.value),
                        'ray_ids': ids, 'n_distinct_rays': len(set(ids)), 'overlaps_sq': ov,
                        'rays': [[[round(z.real, 4), round(z.imag, 4)] for z in r] for r in rs]})
    json.dump({'lib': lib, 'idx': idx, 'G_diag': gd, 'tight': out}, open(sys.argv[4], 'w'), indent=1)
    for t in out:
        print(t['word'], t['margin'], t['ray_ids'], t['n_distinct_rays'])


if __name__ == '__main__':
    main()
