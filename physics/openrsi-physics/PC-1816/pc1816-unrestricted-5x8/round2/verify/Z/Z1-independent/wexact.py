#!/usr/bin/env python3
"""EXACT membership certificates G in W for chosen exact points of
certs/pointsG_target.json (target eis21_24:Z6c_13_o6) -- goes beyond the
track, which only claims W-membership numerically.

For every word w (3^7) we produce Hermitian 2x2 matrices Y_x over Q(omega),
Y_x >= 0 (checked exactly), with  G = sum_x C_x Y_x C_x^dag  exactly, where
C_x = [c1 c2] is the exact Q(omega) basis of a_x^perp from exact_check.py.
Then every word is excludable by one Bob setting at G, i.e. G in W.
Recipe: numerical max-margin decomposition (wcheck.py formulation, Clarabel),
convert to C-coordinates, round to rationals (denominator 10^12), absorb the
exact residual by an exact linear solve (pivoted Gaussian elimination on the
9 x 28 rational system), then check PSD of every block exactly.
Usage: python -B wexact.py LABEL [LABEL ...]   -> wexact_<label>.json
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_check as X  # noqa: E402
import wcheck as WC  # noqa: E402

DEN = 10 ** 12


def herm9(M):
    """9 rational coordinates of a Hermitian Q(omega) matrix."""
    return [X.real(M[0][0]), X.real(M[1][1]), X.real(M[2][2]),
            M[0][1][0], M[0][1][1], M[0][2][0], M[0][2][1], M[1][2][0], M[1][2][1]]


def outer(u, v):
    return [[X.mul(u[i], X.cj(v[j])) for j in range(3)] for i in range(3)]


def madd(A, B):
    return [[X.add(A[i][j], B[i][j]) for j in range(3)] for i in range(3)]


def mscale(A, s):
    return [[X.mul(A[i][j], s) for j in range(3)] for i in range(3)]


def block_terms(c1, c2):
    """matrices of C Y C^dag for the 4 rational coordinates (y11, y22, p, q), y12 = p + q omega."""
    T11 = outer(c1, c1)
    T22 = outer(c2, c2)
    A = outer(c1, c2)      # coefficient of y12: y12 * c1 c2^dag + conj(y12) * c2 c1^dag
    Bm = outer(c2, c1)
    Tp = madd(A, Bm)                                        # y12 = 1
    Tq = madd(mscale(A, X.OMEGA), mscale(Bm, X.cj(X.OMEGA)))  # y12 = omega
    return [T11, T22, Tp, Tq]


def solve_exact(L, r):
    """one solution of L z = r (L: 9 x n Fractions), pivoted elimination; None if inconsistent."""
    m, n = len(L), len(L[0])
    A = [row[:] + [r[i]] for i, row in enumerate(L)]
    piv = []
    row = 0
    for col in range(n):
        best = None
        for i in range(row, m):
            if A[i][col] != 0 and (best is None or abs(A[i][col]) > abs(A[best][col])):
                best = i
        if best is None:
            continue
        A[row], A[best] = A[best], A[row]
        pv = A[row][col]
        A[row] = [x / pv for x in A[row]]
        for i in range(m):
            if i != row and A[i][col] != 0:
                f = A[i][col]
                A[i] = [a - f * b for a, b in zip(A[i], A[row])]
        piv.append(col)
        row += 1
        if row == m:
            break
    for i in range(row, m):
        if A[i][n] != 0:
            return None
    z = [Fr(0)] * n
    for i, col in enumerate(piv):
        z[col] = A[i][n]
    return z


def fr(x):
    return Fr(int(round(x * DEN)), DEN)


def main():
    labels = sys.argv[1:]
    cert = json.load(open(X.CERTS['pointsG']))
    cols = [[(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
    bases, _, _ = X.build_config(cols, tuple(cert['gen']))
    m = len(bases)
    # exact perp bases and their coordinate maps
    exact = {}
    for x in range(m):
        for o in range(3):
            a = bases[x][o]
            c1, c2 = X.perp_basis(a)
            T = block_terms(c1, c2)
            Lb = [herm9(t) for t in T]                     # 4 columns of 9
            Cf = np.array([[X.to_c(t) for t in c1], [X.to_c(t) for t in c2]]).T   # 3x2 float
            exact[(x, o)] = (c1, c2, Lb, Cf)
    al = [[np.array([X.to_c(t) for t in v]) for v in B] for B in bases]
    rb = {(x, o): WC.ray_blocks(al[x][o]) for x in range(m) for o in range(3)}
    words = list(itertools.product(range(3), repeat=m))
    for lab in labels:
        t0 = time.time()
        P = [p for p in cert['points'] if p['label'] == lab][0]
        G = X.parse_mat(P['G'])
        g9 = herm9(G)
        Gf = np.array([[X.to_c(e) for e in row] for row in G])
        g = WC.vec9(Gf)
        nok = 0
        fails = []
        minpiv = None
        for w in words:
            keys = [(x, o) for x, o in enumerate(w)]
            st, xs = WC.solve_clarabel([rb[k][1] for k in keys], g)
            Ys = []
            for i, k in enumerate(keys):
                B = rb[k][0]
                x11, x22, re, im = xs[1 + 4 * i:5 + 4 * i]
                Xm = np.array([[x11, re + 1j * im], [re - 1j * im, x22]])
                Pm = B @ Xm @ B.conj().T
                Cf = exact[k][3]
                Cp = np.linalg.pinv(Cf)
                Y = Cp @ Pm @ Cp.conj().T
                y11, y22, y12 = Y[0, 0].real, Y[1, 1].real, Y[0, 1]
                q = 2 * y12.imag / 3 ** 0.5
                p = y12.real + q / 2
                Ys.append([fr(y11), fr(y22), fr(p), fr(q)])
            # exact residual
            L = [[Fr(0)] * (4 * m) for _ in range(9)]
            S = [Fr(0)] * 9
            for i, k in enumerate(keys):
                Lb = exact[k][2]
                for j in range(4):
                    for r in range(9):
                        L[r][4 * i + j] = Lb[j][r]
                        S[r] += Lb[j][r] * Ys[i][j]
            R = [g9[r] - S[r] for r in range(9)]
            z = solve_exact(L, R)
            ok = z is not None
            if ok:
                for i in range(m):
                    y11, y22, p, q = [Ys[i][j] + z[4 * i + j] for j in range(4)]
                    det = y11 * y22 - (p * p - p * q + q * q)
                    if not (y11 >= 0 and y22 >= 0 and det >= 0):
                        ok = False
                        break
                    v = min(y11, y22, det)
                    minpiv = v if minpiv is None or v < minpiv else minpiv
                # re-verify the identity exactly from scratch
                if ok:
                    Ssum = [[X.ZERO] * 3 for _ in range(3)]
                    for i, k in enumerate(keys):
                        c1, c2 = exact[k][0], exact[k][1]
                        y11, y22, p, q = [Ys[i][j] + z[4 * i + j] for j in range(4)]
                        y12 = (p, q)
                        Mx = madd(madd(mscale(outer(c1, c1), (y11, Fr(0))), mscale(outer(c2, c2), (y22, Fr(0)))),
                                  madd(mscale(outer(c1, c2), y12), mscale(outer(c2, c1), X.cj(y12))))
                        Ssum = madd(Ssum, Mx)
                    ok = Ssum == G
            if ok:
                nok += 1
            else:
                fails.append(''.join(map(str, w)))
        res = {'label': lab, 'n_words': len(words), 'n_exact_ok': nok, 'failed_words': fails,
               'eig': np.linalg.eigvalsh(Gf).tolist(), 'time_s': time.time() - t0}
        json.dump(res, open(os.path.join(HERE, 'wexact_%s.json' % lab.replace('(', '_').replace(')', '').replace(',', '_')), 'w'), indent=1)
        print('%s: %d/%d words with exact decompositions (G in W exactly: %s), failed %s, eig %s, %.0fs' % (
            lab, nok, len(words), nok == len(words), fails[:10], np.round(res['eig'], 4), res['time_s']), flush=True)


if __name__ == '__main__':
    main()
