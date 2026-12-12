#!/usr/bin/env python3
"""Pricing-free lower bound on the fractional POVM cover at G = I (claim N6).
If T is excludable at I, the generators compatible with T (lines hitting all of T,
planes a^perp with a in every word of T) have I in their cone, hence span C^3,
hence contain a minimal spanning subset: 3 independent lines, a plane and a line
outside it, or two distinct planes.  So T lies inside one of the 'relaxed columns'
= intersections of the masks of such subsets.  The LP cover over ALL relaxed
columns is therefore a valid lower bound on the true fractional cover.
NUMERICAL (HiGHS LP).  Usage: rank_relax.py out.json idx1 [idx2 ...]"""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
import scipy.sparse as sp  # noqa: E402
from scipy.optimize import linprog  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cover_check as CC  # noqa: E402  (own code: library, generators, masks)


def run(idx):
    t0 = time.time()
    C = CC.Config(idx)
    nl = C.nl
    Lm = C.masks[:nl]
    Pm = C.masks[nl:]
    L = np.array(C.lines)
    cols = {}

    def add(col):
        if col.any():
            k = np.packbits(col).tobytes()
            if k not in cols:
                cols[k] = col
    for i, j in itertools.combinations(range(nl), 2):
        Mij = Lm[i] & Lm[j]
        if not Mij.any():
            continue
        for k in range(j + 1, nl):
            if abs(np.linalg.det(L[[i, j, k]])) < 1e-9:
                continue
            add(Mij & Lm[k])
    for p, a in enumerate(C.distinct):
        for l in range(nl):
            if abs(np.vdot(a, L[l])) > 1e-9:
                add(Pm[p] & Lm[l])
        for q in range(p + 1, len(C.distinct)):
            add(Pm[p] & Pm[q])
    colsl = list(cols.values())
    A = sp.csr_matrix(np.array(colsl, dtype=float).T)
    nw = len(C.words)
    res = linprog(np.ones(len(colsl)), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, None), method='highs')
    mu = np.maximum(-res.ineqlin.marginals, 0)
    # independent dual check: max over relaxed columns of mu(col)
    U = float(max(mu @ c for c in colsl))
    return {'idx': idx, 'n_relaxed_columns': len(colsl), 'lp_status': res.status, 'relaxed_lp': float(res.fun),
            'dual_sum': float(mu.sum()), 'dual_max_column': U, 'farley_from_dual': float(mu.sum() / max(1.0, U)),
            'time': round(time.time() - t0, 1), 'label': 'numerical (LP over rank-relaxed columns; valid lower bound)'}


if __name__ == '__main__':
    outp = sys.argv[1]
    with open(outp, 'a') as f:
        for s in sys.argv[2:]:
            r = run([int(t) for t in s.split(',')])
            f.write(json.dumps(r) + '\n'); f.flush()
            print(json.dumps(r), flush=True)
