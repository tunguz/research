#!/usr/bin/env python3
"""Primal side of the fractional cover at G = I (verifier N3).

Reads the track's 495 final columns (word bitmasks), checks with OWN code that
each column T is excludable by one Bob POVM at G = I:
  * line-only columns (no ray common to all words of T): LP
    I = sum_g c_g v_g v_g^dag / |v_g|^2, c >= 0, over lines hitting every word
    of T; HiGHS vertex, then the support system is re-solved in EXACT rational
    arithmetic (real/imaginary parts in the basis {1, i sqrt3}) and c >= 0
    checked exactly;
  * columns with a common ray: conic residual test (CVXPY/Clarabel), numerical.
Then the master LP  min sum x_T  s.t. every word covered  is re-solved with
HiGHS over these columns (upper bound on the fractional cover at I if all
columns are feasible).  Usage: primal_check.py in.json out.json
"""
import json
import os
import sys
from fractions import Fraction as Fr

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import geom  # noqa: E402
from geom import mul, conj  # noqa: E402
from milp_price import Pricer, exact_feasible  # noqa: E402


def exact_rows(v):
    """9 rational numbers: vec of v v^dag / |v|^2 in (diag; Re, Im/sqrt3 of 01, 02, 12)"""
    n2 = sum(mul(x, conj(x))[0] for x in v)
    out = [mul(v[i], conj(v[i]))[0] / n2 for i in range(3)]
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        e = mul(v[i], conj(v[j]))
        out += [e[0] / n2, e[1] / n2]
    return out


def solve_exact(A, b):
    """Gaussian elimination over Q; A: list of rows (9 x k).  Returns x or None if inconsistent."""
    m, k = len(A), len(A[0])
    M = [list(A[r]) + [b[r]] for r in range(m)]
    piv = []
    r = 0
    for c in range(k):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    for i in range(r, m):
        if M[i][k] != 0:
            return None
    x = [Fr(0)] * k
    for i, c in enumerate(piv):
        x[c] = M[i][k]
    return x


if __name__ == '__main__':
    inp, outp = sys.argv[1], sys.argv[2]
    d = json.load(open(inp))
    C = geom.Config([10, 11, 12, 14, 16, 19])
    P = Pricer(C, 8)
    cols = [int(h, 16) for h in d['final_columns_hex']]
    Lrows = [exact_rows(v) for v in C.lines]
    Lf = np.array([[float(x) for x in r] for r in Lrows]).T  # 9 x nl
    bI = [Fr(1), Fr(1), Fr(1)] + [Fr(0)] * 6
    res = []
    for ci, mask in enumerate(cols):
        T = [i for i in range(C.nw) if (mask >> i) & 1]
        Ls = [g for g in range(P.nl) if all(w in P.hitL[g] for w in T)]
        Ps = [a for a in range(P.nd) if all(w in P.hitP[a] for w in T)]
        rec = {'col': ci, 'size': len(T), 'nlines': len(Ls), 'nplanes': len(Ps)}
        exact_ok = False
        if Ls:
            lp = linprog(np.zeros(len(Ls)), A_eq=Lf[:, Ls], b_eq=[float(x) for x in bI],
                         bounds=[(0, None)] * len(Ls), method='highs-ds')
            rec['lp_status'] = int(lp.status)
            if lp.status == 0:
                supp = [Ls[q] for q in range(len(Ls)) if lp.x[q] > 1e-10]
                A = [[Lrows[g][r] for g in supp] for r in range(9)]
                x = solve_exact(A, bI)
                if x is not None and all(xx >= 0 for xx in x):
                    exact_ok = True
                    rec['exact_support'] = len(supp)
        rec['exact_line_feasible'] = exact_ok
        if not exact_ok:
            ex = exact_feasible(C, P, T)
            rec['conic_resid'] = ex['resid']
        res.append(rec)
    feas = [r['exact_line_feasible'] or r.get('conic_resid', 1) < 1e-7 for r in res]
    # master LP over the columns
    A = np.zeros((C.nw, len(cols)))
    for j, mask in enumerate(cols):
        for i in range(C.nw):
            if (mask >> i) & 1:
                A[i, j] = 1
    lp = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(C.nw), bounds=[(0, None)] * len(cols), method='highs')
    out = {'ncols': len(cols), 'n_exact_line_feasible': sum(r['exact_line_feasible'] for r in res),
           'n_feasible_total': int(sum(feas)), 'all_feasible': bool(all(feas)),
           'max_col_size': max(r['size'] for r in res), 'min_col_size': min(r['size'] for r in res),
           'cols_with_planes': sum(1 for r in res if r['nplanes'] > 0),
           'master_lp_status': int(lp.status), 'master_lp_value': float(lp.fun) if lp.status == 0 else None,
           'nonexact_resids': sorted(r['conic_resid'] for r in res if 'conic_resid' in r)[-5:],
           'label': 'exact (line-only columns) / numerical (master LP value, plane columns)',
           'cols': res}
    json.dump(out, open(outp, 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'cols'}))
