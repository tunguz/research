#!/usr/bin/env python3
"""Upper side of 'LP 7 / integer program 7' for the 3359-column pool: find an explicit
7-cover in the pool (HiGHS MILP), verify it covers all 2187 words by boolean OR, and verify
that it does so with integer arithmetic only.  Also re-solves the pool LP with two HiGHS
methods and reports the dual value.  Independent of fl_common (uses indep_pool_cert).
Usage: explicit_cover.py out.json min_size files..."""
import json
import os
import sys

import numpy as np
from scipy import sparse
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_pool_cert as IP  # noqa: E402

NW = IP.NW


def main():
    out, min_size, files = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
    B = IP.build_bases()
    perms = IP.symmetry_word_perms(B)
    pool = IP.close_under(IP.load_base(files, min_size), perms)
    keys = sorted(pool.keys())
    M = np.array([pool[k] for k in keys])
    N = M.shape[0]
    A = sparse.csr_matrix(M.T.astype(float))
    rec = {'pool': N}
    for meth in ('highs-ds', 'highs-ipm'):
        lp = linprog(np.ones(N), A_ub=-A, b_ub=-np.ones(NW), bounds=(0, None), method=meth)
        rec['lp_' + meth] = float(lp.fun)
    res = milp(np.ones(N), constraints=LinearConstraint(A, lb=np.ones(NW), ub=np.inf), integrality=np.ones(N),
               bounds=Bounds(0, 1), options={'time_limit': 120})
    sel = [j for j in range(N) if res.x[j] > 0.5]
    cov = M[sel].any(axis=0)
    rec['milp_value'] = len(sel)
    rec['explicit_cover_size'] = len(sel)
    rec['explicit_cover_covers_all'] = bool(cov.all())
    rec['explicit_cover_column_sizes'] = sorted((int(M[j].sum()) for j in sel), reverse=True)
    y = IP.load_weights()
    yi = np.array([int(v * 2088) for v in y], dtype=np.int64)
    rec['explicit_cover_column_weights_x2088'] = [int(M[j].astype(np.int64) @ yi) for j in sel]
    np.savez_compressed(out.replace('.json', '.npz'), packed=np.array([np.packbits(M[j]) for j in sel]))
    json.dump(rec, open(out, 'w'), indent=1)
    print(json.dumps(rec, indent=1))


if __name__ == '__main__':
    main()
