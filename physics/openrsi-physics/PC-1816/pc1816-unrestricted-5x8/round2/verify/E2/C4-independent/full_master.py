#!/usr/bin/env python3
"""Full relaxation = W itself: master over ALL words (no cutting planes), Clarabel at a
given tolerance.  Used to probe the ambiguous orbits and controls (numerical).
Usage: full_master.py IDXJSON DIRS(list of 'k,s') TOLS(list) OUT.jsonl"""
import json, os, sys, time, itertools
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy import sparse
import clarabel
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlib


def solve_full(cfg, d, tol, blocks):
    nr = sum(len(bk) for bk in blocks)
    n = 9 + 4 * nr
    rows, cols, vals = [], [], []
    row = 0; off = 9; beq = []
    for bk in blocks:
        for i in range(9):
            rows.append(row + i); cols.append(i); vals.append(-1.0)
        for ray in bk:
            Mr = cfg.M[ray]
            nz = np.nonzero(Mr)
            for i, j in zip(*nz):
                rows.append(row + i); cols.append(off + j); vals.append(Mr[i, j])
            off += 4
        row += 9; beq += [0.0] * 9
    for i in range(3):
        rows.append(row); cols.append(i); vals.append(1.0)
    beq.append(1.0); row += 1; neq = row
    for t in range(nr):
        for j in range(4):
            rows.append(row + j); cols.append(9 + 4 * t + j); vals.append(-1.0)
        row += 4
    A = sparse.csc_matrix((vals, (rows, cols)), shape=(row, n))
    b = np.concatenate([np.array(beq), np.zeros(4 * nr)])
    cones = [clarabel.ZeroConeT(neq)] + [clarabel.SecondOrderConeT(4)] * nr
    c = np.zeros(n); c[:9] = -d
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    st.tol_ktratio = min(1e-6, tol)
    st.max_iter = 500
    t0 = time.time()
    sol = clarabel.DefaultSolver(sparse.csc_matrix((n, n)), c, A, b, cones, st).solve()
    g = np.array(sol.x[:9])
    # primal residual of the equality block
    x = np.array(sol.x)
    r = A[:neq] @ x - b[:neq]
    return float(d @ g), g, str(sol.status), float(np.abs(r).max()), float(-sol.obj_val), time.time() - t0, sol.iterations


def main():
    idx = json.loads(sys.argv[1])
    dirs = [tuple(int(t) for t in s.split(',')) for s in json.loads(sys.argv[2])]
    tols = json.loads(sys.argv[3])
    out = sys.argv[4]
    cfg = wlib.Config(idx)
    blocks = sorted(set(cfg.word_rays(w) for w in itertools.product(range(3), repeat=cfg.m)))
    D = {(k, s): d for (k, s, d) in wlib.gellmann16()}
    with open(out, 'a') as f:
        for (k, s) in dirs:
            for tol in tols:
                val, g, st, res, obj, tm, it = solve_full(cfg, D[(k, s)], tol, blocks)
                rec = {'idx': idx, 'k': k, 'sign': s, 'tol': tol, 'ext': val, 'status': st, 'eq_resid': res,
                       'obj': obj, 'time': tm, 'iters': it, 'n_blocks': len(blocks), 'g': g.tolist()}
                f.write(json.dumps(rec) + '\n'); f.flush()
                print(idx, k, s, 'tol %.0e' % tol, 'ext %.4g' % val, st, 'resid %.2g' % res, 'obj %.4g' % obj, 'it', it, '%.1fs' % tm, flush=True)


if __name__ == '__main__':
    main()
