#!/usr/bin/env python3
"""Verifier C4: first-order (tangent-cone) analysis at I/3.
Since W is convex and contains I/3, W - I/3 lies in  T = {X : tr X = 0, X in cl(K_w + R I) for all w}.
We compute  t(D) = max <D, X>  s.t.  tr X = 0, ||X||_F <= 1, X + t_w I in K_w (t_w free) for all words w.
t(+-D_k) = 0 for all k would certify W = {I/3} at first order; t(D) > 0 means the linearisation is
nontrivial in direction D, so any proof of W = {I/3} must use second-order (curvature) information.
Numerical.  Usage: tangent_cone.py IDXJSON OUT.jsonl"""
import itertools, json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy import sparse
import clarabel
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlib

EI = wlib.h2x(np.eye(3))


def main():
    idx = json.loads(sys.argv[1])
    out = sys.argv[2]
    cfg = wlib.Config(idx)
    blocks = sorted(set(cfg.word_rays(w) for w in itertools.product(range(3), repeat=7)))
    nb = len(blocks)
    nr = sum(len(b) for b in blocks)
    # variables: X (9), t_w (nb), u (4 nr)
    n = 9 + nb + 4 * nr
    rows, cols, vals = [], [], []
    row = 0
    off = 9 + nb
    for bi, bk in enumerate(blocks):
        # sum M u - X - t_w EI = 0
        for i in range(9):
            rows.append(row + i); cols.append(i); vals.append(-1.0)
            if EI[i] != 0:
                rows.append(row + i); cols.append(9 + bi); vals.append(-EI[i])
        for ray in bk:
            Mr = cfg.M[ray]
            for i, j in zip(*np.nonzero(Mr)):
                rows.append(row + i); cols.append(off + j); vals.append(Mr[i, j])
            off += 4
        row += 9
    for i in range(3):
        rows.append(row); cols.append(i); vals.append(1.0)
    row += 1
    neq = row
    # ||X|| <= 1 : SOC10 (1, X)
    rows.append(row); cols.append(0); vals.append(0.0)  # placeholder keeps row (s0 = 1)
    for i in range(9):
        rows.append(row + 1 + i); cols.append(i); vals.append(-1.0)
    row += 10
    for t in range(nr):
        for j in range(4):
            rows.append(row + j); cols.append(9 + nb + 4 * t + j); vals.append(-1.0)
        row += 4
    A = sparse.csc_matrix((vals, (rows, cols)), shape=(row, n))
    b = np.zeros(row); b[neq] = 1.0
    cones = [clarabel.ZeroConeT(neq), clarabel.SecondOrderConeT(10)] + [clarabel.SecondOrderConeT(4)] * nr
    with open(out, 'a') as f:
        for (k, s, d) in wlib.gellmann16():
            c = np.zeros(n); c[:9] = -d
            st = clarabel.DefaultSettings(); st.verbose = False
            st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9; st.max_iter = 400
            t0 = time.time()
            sol = clarabel.DefaultSolver(sparse.csc_matrix((n, n)), c, A, b, cones, st).solve()
            x = np.array(sol.x[:9])
            rec = {'idx': idx, 'k': k, 'sign': s, 'tangent_value': float(d @ x), 'status': str(sol.status),
                   'X_norm': float(np.linalg.norm(x)), 'time': time.time() - t0}
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(idx, k, s, 'tangent %.4g' % rec['tangent_value'], rec['status'], '%.1fs' % rec['time'], flush=True)


if __name__ == '__main__':
    main()
