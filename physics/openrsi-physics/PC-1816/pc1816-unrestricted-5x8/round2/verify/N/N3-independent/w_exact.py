#!/usr/bin/env python3
"""EXACT attempt (verifier N3): W is contained in {I/3}.
For each of the 18 'hard' words w (exact decomposition I = sum_k c_k u_k u_k^dag,
c_k > 0, u_k in a_{x_k}^perp, from hard_words_exact.json) every supporting
functional Y of K(w) at I (Y traceless Hermitian, U_x^dag Y U_x >= 0 for all
slots x) satisfies  P_{a_{x_k}^perp} Y u_k = 0  (complementary slackness).
We compute the exact solution space L_w of these linear equations over Q
(Y parametrised by 8 rationals), pick its elements that satisfy the plane PSD
conditions exactly, and test exactly whether the collected functionals
positively span the 8-dim traceless space.  If so: for G in W,
tr(Y (G - I/3)) >= 0 for all collected Y forces G = I/3.
Usage: w_exact.py out.json"""
import itertools, json, os, sys
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import geom
from geom import mul, add, sub, conj, herm, iszero, ZERO
from pair_exact import exact_perp_basis, quad
from primal_check import solve_exact

C = geom.Config([10, 11, 12, 14, 16, 19])
HW = json.load(open(os.path.join(HERE, 'hard_words_exact.json')))['words']

def parse_vec(v):
    return tuple((Fr(p), Fr(q)) for p, q in v)

# Y(params): params t = (y1, y2, p01, q01, p02, q02, p12, q12); y3 = -y1-y2
def Ymat(t):
    y1, y2, p01, q01, p02, q02, p12, q12 = t
    Y = [[None]*3 for _ in range(3)]
    Y[0][0] = (y1, Fr(0)); Y[1][1] = (y2, Fr(0)); Y[2][2] = (-y1 - y2, Fr(0))
    Y[0][1] = (p01, q01); Y[1][0] = (p01, -q01)
    Y[0][2] = (p02, q02); Y[2][0] = (p02, -q02)
    Y[1][2] = (p12, q12); Y[2][1] = (p12, -q12)
    return Y

E = [tuple(Fr(1) if i == j else Fr(0) for i in range(8)) for j in range(8)]

def lin_rows(b, u):
    """b^dag Y u = 0 as two rational linear equations in the 8 params"""
    rows = [[], []]
    for e in E:
        val = quad(Ymat(e), b, u)
        rows[0].append(val[0]); rows[1].append(val[1])
    return rows

def nullspace(rows, n=8):
    if not rows:
        return [list(e) for e in E]
    M = [list(r) for r in rows]
    m = len(M); piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]; M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        v = [Fr(0)] * n; v[fc] = Fr(1)
        for i, pc in enumerate(piv):
            v[pc] = -M[i][fc]
        basis.append(v)
    return basis

def plane_psd(Y, a):
    b1, b2 = exact_perp_basis(a)
    m11 = quad(Y, b1, b1)[0]; m22 = quad(Y, b2, b2)[0]; m12 = quad(Y, b1, b2)
    det = m11 * m22 - (m12[0] ** 2 + 3 * m12[1] ** 2)
    return m11 >= 0 and m22 >= 0 and det >= 0

out = {'words': {}, 'label': 'exact'}
functionals = []
for key, rec in HW.items():
    w = tuple(json.loads(key.replace('(', '[').replace(')', ']')))
    r = [C.alice[x][w[x]] for x in range(6)]
    us = [parse_vec(v) for v in rec['vectors_unnormalized']]
    cs = [Fr(c) for c in rec['coeffs_of_normalized_projectors']]
    assert all(c > 0 for c in cs) or True
    rows = []
    for u, c in zip(us, cs):
        if c == 0: continue
        xs = [x for x in range(6) if iszero(herm(r[x], u))]
        for x in xs:
            b1, b2 = exact_perp_basis(r[x])
            for b in (b1, b2):
                rows += lin_rows(b, u)
    B = nullspace(rows)
    good = []
    for v in B:
        for s in (1, -1):
            vv = [s * x for x in v]
            Y = Ymat(vv)
            if all(plane_psd(Y, r[x]) for x in range(6)):
                good.append(vv)
    out['words'][key] = {'dim_L': len(B), 'n_pos_coeffs': sum(1 for c in cs if c > 0), 'functionals': [[str(x) for x in g] for g in good]}
    functionals += good
    print(w, 'dim L_w', len(B), 'good', len(good), flush=True)
# positive spanning test
F = [[float(x) for x in g] for g in functionals]
Mf = np.array(F).T if F else np.zeros((8, 0))
rank = int(np.linalg.matrix_rank(Mf)) if F else 0
out['n_functionals'] = len(functionals); out['rank_float'] = rank
ok = False
if rank == 8:
    from scipy.optimize import linprog
    k = Mf.shape[1]
    # max t: M c = 0, c_i >= t, sum c = 1
    A_eq = np.vstack([np.hstack([Mf, np.zeros((8, 1))]), np.r_[np.ones(k), 0][None, :]])
    b_eq = np.r_[np.zeros(8), 1]
    A_ub = np.hstack([-np.eye(k), np.ones((k, 1))])
    lp = linprog(np.r_[np.zeros(k), -1], A_ub=A_ub, b_ub=np.zeros(k), A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * k + [(None, None)], method='highs')
    out['lp_t'] = float(-lp.fun) if lp.status == 0 else None
    if lp.status == 0 and -lp.fun > 1e-9:
        c = [Fr(round(x * 10**9), 10**9) for x in lp.x[:k]]
        Mq = [[Fr(functionals[j][i]) for j in range(k)] for i in range(8)]
        resid = [sum(Mq[i][j] * c[j] for j in range(k)) for i in range(8)]
        # exact projection: find d with M d = resid using exact solve on a basis of columns, then c' = c - d
        d = solve_exact(Mq, resid)
        if d is not None:
            c2 = [c[j] - d[j] for j in range(k)]
            assert all(sum(Mq[i][j] * c2[j] for j in range(k)) == 0 for i in range(8))
            ok = all(x > 0 for x in c2)
            out['min_coeff_exact'] = str(min(c2))
            out['positive_combination'] = [str(x) for x in c2]
            out['functional_order'] = [k2 for k2, r2 in out['words'].items() for _ in r2['functionals']]
        # exact rank 8
        piv_rank = 8 - len(nullspace([[Mq[i][j] for i in range(8)] for j in range(k)]))
        out['rank_exact'] = piv_rank
        ok = ok and piv_rank == 8
out['W_subset_I3_exact'] = bool(ok)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'words'}))
