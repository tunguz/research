#!/usr/bin/env python3
"""Robust-membership check of the largest-lambda_max point found by the extent ascent:
G' = (1-t) G + t I/3 (t = 0.02); maximise s such that, for every word, G' = sum_x U_x Y_x U_x^dag with
Y_x - s I PSD.  s > 0 with tiny residual means G' lies in W with an interior margin (numerical, robust).
Also confirms that the two 'root orders' of the 4-MUB set give identical bases."""
import json, os, sys
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
import scipy.sparse as sp
import cvxpy as cp
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import c4lib as L

specs = L.load_specs()
out = {}
# 4-MUB in both root orders
A = L.Conf('a', *specs['mubF6_s3:000|002|004']); B = L.Conf('b', *specs['mubF12_s3:000|004|008'])
same = all(any(np.allclose(np.sort(np.abs(K.conj().T @ M), axis=None), [0] * 6 + [1] * 3, atol=1e-12) for K in B.bases) for M in A.bases) and len(A.bases) == len(B.bases)
out['mub4_both_root_orders_same_bases'] = bool(same)
print('4-MUB both root orders same bases:', same)

def robust(nm, Gp):
    C = L.Conf(nm, *specs[nm])
    m, nw = C.m, len(C.words)
    rows, cols, vals = [], [], []
    for k, w in enumerate(C.words):
        for x, o in enumerate(w):
            R = C.Rmap[x][o]
            for i in range(9):
                for j in range(4):
                    if abs(R[i, j]) > 1e-15:
                        rows.append(9 * k + i); cols.append(4 * (k * m + x) + j); vals.append(R[i, j])
    Amat = sp.csr_matrix((vals, (rows, cols)), shape=(9 * nw, 4 * m * nw))
    y = cp.Variable(4 * m * nw); s = cp.Variable()
    Y4 = cp.reshape(y, (m * nw, 4), order='C')
    p, q, r, t = Y4[:, 0], Y4[:, 1], Y4[:, 2], Y4[:, 3]
    gv = L.vec_from_herm(Gp)
    cons = [cp.SOC(p + q - 2 * s, cp.vstack([p - q, 2 * r, 2 * t]), axis=0), Amat @ y == np.tile(gv, nw), s <= 1]
    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL)
    yv = np.asarray(y.value).reshape(-1, 4)
    res = 0.0; miny = np.inf
    for k, w in enumerate(C.words):
        S = np.zeros(9)
        for x, o in enumerate(w):
            pq = yv[k * m + x]; S += C.Rmap[x][o] @ pq
            Y = np.array([[pq[0], pq[2] + 1j * pq[3]], [pq[2] - 1j * pq[3], pq[1]]])
            miny = min(miny, np.linalg.eigvalsh(Y)[0])
        res = max(res, np.abs(S - gv).max())
    return prob.status, float(s.value), res, float(miny)

for nm in ['mubF6_s6:000|001|003|004|010|015', 'mubF6_s6:000|001|002|003|012|015']:
    e = json.load(open(os.path.join(HERE, 'data', 'extent_%s.json' % nm.replace(':', '_').replace('|', '-'))))
    G = np.array([[complex(*z) for z in row] for row in e['lambda_max']['point']['G']])
    for tt in (0.02, 0.1):
        Gp = (1 - tt) * G + tt * np.eye(3) / 3
        st, sv, res, miny = robust(nm, Gp)
        lam = float(np.linalg.eigvalsh(Gp)[-1])
        out['%s_t%.2f' % (nm, tt)] = {'lambda_max_of_Gprime': lam, 'status': st, 'interior_margin_s': sv, 'max_residual': res, 'min_eig_Y': miny,
                                     'eig': sorted(np.linalg.eigvalsh(Gp).tolist())}
        print(nm, 't', tt, 'lambda_max(G\') %.5f' % lam, st, 'margin s %.3e res %.1e minY %.3e' % (sv, res, miny), flush=True)
json.dump(out, open(os.path.join(HERE, 'data', 'robust_point.json'), 'w'), indent=1)
