#!/usr/bin/env python3
"""EXACT certificate that a rational diagonal G0 lies in W (E57 configuration),
for the words not handled by exact_wpoint.py's special-line LP.
For a word w: P_x = U_x Y_x U_x^dag with U_x = [u1 u2] an exact Q(omega) basis of
a_x^perp (verify_wempty.plane) and Y_x = [[y11, y12], [conj y12, y22]] Hermitian over
Q(omega).  Float step: maximize the smallest eigenvalue of the Y_x (cvxpy/Clarabel)
subject to sum_x P_x = G0.  Exact step: round the Y_x, re-solve exactly for 9
pivot coordinates so that sum_x P_x = G0 holds exactly, check every Y_x PSD exactly
(y11 >= 0, y22 >= 0, y11*y22 - |y12|^2 >= 0, |p + q omega|^2 = p^2 - pq + q^2),
and re-check the identity exactly.  Combined with exact_wpoint.py (other words),
every word is excludable at G0, so G0 is in W (W non-empty), EXACT.
Usage: python exact_wpoint2.py 1,4,11,12,16,17 47/200,153/400,153/400 words.json out.json"""
import json
import os
import sys
import time
from fractions import Fraction

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
import cvxpy as cp  # noqa: E402

sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_wempty as VW  # noqa: E402
from exact_wpoint import coords, solve_exact  # noqa: E402

OM = np.exp(2j * np.pi / 3)
S3 = np.sqrt(3) / 2


def qc(x):
    return complex(float(x.p) + float(x.q) * OM)


def Qe(p, q=0):
    return VW.Q(p, q, True)


def main():
    idx = [int(t) for t in sys.argv[1].split(',')]
    g = [Fraction(t) for t in sys.argv[2].split(',')]
    words = json.load(open(sys.argv[3]))
    rays, bases = VW.library('e57')
    al = [[rays[k] for k in bases[b]] for b in idx]
    m = len(al)
    G0 = np.diag([float(t) for t in g]).astype(complex)
    G0c = [g[0], g[1], g[2], 0, 0, 0, 0, 0, 0]
    U = {}
    for x in range(m):
        for o in range(3):
            u1, u2 = VW.plane(al[x][o])
            U[(x, o)] = (u1, u2)
    # linear map: coordinates of U Y U^dag for the 4 rational parameters (y11, y22, p, q)
    def basis_mats(u1, u2):
        one, zero = Qe(1), Qe(0)
        out = []
        for (y11, y22, y12) in ((one, zero, zero), (zero, one, zero), (zero, zero, Qe(1, 0)), (zero, zero, Qe(0, 1))):
            Y = [[y11, y12], [y12.conj(), y22]]
            Ucols = [u1, u2]
            M = [[Qe(0) for _ in range(3)] for _ in range(3)]
            for i in range(3):
                for j in range(3):
                    s = Qe(0)
                    for a in range(2):
                        for b in range(2):
                            s = s + Ucols[a][i] * Y[a][b] * Ucols[b][j].conj()
                    M[i][j] = s
            out.append(coords(M))
        return out
    BM = {k: basis_mats(*U[k]) for k in U}
    res_words = []
    t0 = time.time()
    n_ok = 0
    for w in words:
        Uf = [np.array([[qc(t) for t in U[(x, w[x])][0]], [qc(t) for t in U[(x, w[x])][1]]]).T for x in range(m)]
        Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(m)]
        s = cp.Variable()
        expr = sum(Uf[x] @ Ys[x] @ Uf[x].conj().T for x in range(m))
        sc = [np.linalg.norm(Uf[x]) ** 2 for x in range(m)]
        pr = cp.Problem(cp.Maximize(s), [expr == G0, s <= 1] + [Ys[x] * sc[x] - s * np.eye(2) >> 0 for x in range(m)])
        pr.solve(solver=cp.CLARABEL)
        if s.value is None:
            res_words.append({'word': w, 'ok': False, 'why': 'float infeasible ' + pr.status})
            continue
        # parameters (y11, y22, p, q) per setting, rounded
        par = []
        for x in range(m):
            Y = Ys[x].value
            y12 = Y[0, 1]
            q = y12.imag / S3
            p = y12.real + q / 2
            par.extend([Fraction(float(Y[0, 0].real)).limit_denominator(10 ** 9), Fraction(float(Y[1, 1].real)).limit_denominator(10 ** 9),
                        Fraction(float(p)).limit_denominator(10 ** 9), Fraction(float(q)).limit_denominator(10 ** 9)])
        # columns of the 9 x 4m map
        cols = []
        for x in range(m):
            cols.extend(BM[(x, w[x])])
        A = [[cols[c][r] for c in range(4 * m)] for r in range(9)]
        # choose pivots: greedy exact elimination order; solve for pivots with others fixed
        # residual r = G0c - A par ; find correction d supported on a pivot set with A d = r
        r = [G0c[i] - sum(A[i][c] * par[c] for c in range(4 * m)) for i in range(9)]
        d = solve_exact(A, r)
        if d is None:
            res_words.append({'word': w, 'ok': False, 'why': 'exact system inconsistent', 'margin_float': float(s.value)})
            continue
        par = [a + b for a, b in zip(par, d)]
        ok = True
        for x in range(m):
            y11, y22, p, q = par[4 * x: 4 * x + 4]
            det = y11 * y22 - (p * p - p * q + q * q)
            if not (y11 >= 0 and y22 >= 0 and det >= 0):
                ok = False
        # exact identity recheck
        tot = [sum(A[i][c] * par[c] for c in range(4 * m)) for i in range(9)]
        ok = ok and (tot == G0c)
        res_words.append({'word': w, 'ok': ok, 'margin_float': float(s.value), 'max_correction': float(max(abs(t) for t in d))})
        n_ok += ok
    out = {'lib': 'e57', 'idx': idx, 'G0_diag': [str(t) for t in g], 'n_words': len(words), 'n_exact_ok': n_ok,
           'words': res_words, 'time': round(time.time() - t0, 1)}
    json.dump(out, open(sys.argv[4], 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'words'}), flush=True)
    print([wr for wr in res_words if not wr['ok']][:5])


if __name__ == '__main__':
    main()
