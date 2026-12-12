#!/usr/bin/env python3
"""Exact check that G = I/3 lies in W (every word singly excludable at I) for the
seven-basis Fourier configuration.  For every word w (2187), find c_l >= 0 with
    sum_l c_l v_l v_l^+ / |v_l|^2 = I,
over special lines v_l orthogonal to at least one ray of w (each term then lies
in PSD(a^perp) for a ray a of w, so I is in sum_{a in w} PSD(a^perp)).
The support is found by a floating-point LP (HiGHS); the coefficients are then
recomputed EXACTLY (Fractions in Q(i sqrt3)) on that support by solving the
real 9 x k linear system, and checked: c_l >= 0 and the sum equals I exactly.
Words for which the special-line LP is infeasible are reported (then a general
plane decomposition would be needed).
"""
import json
import sys
from fractions import Fraction as Fr
from itertools import combinations, product

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from indep_check_cuts import (configuration, inner, line_key, qc, qm, qa, qs, Z0, Z1, qabs2)  # noqa: E402
from check_I_in_W import cross_perp  # noqa: E402

S3 = 3 ** 0.5


def tofloat(z):
    return float(z[0]) + 1j * S3 * float(z[1])


def real_coords_exact(M):
    """9 real coordinates of a Hermitian 3x3 over Q(i sqrt3): diag (3), Re and Im/sqrt3 parts of the upper entries.
    Im part of x + y s is y sqrt3; we record y (rational), consistent across all matrices."""
    out = [M[i][i][0] for i in range(3)]
    for i, j in combinations(range(3), 2):
        out += [M[i][j][0], M[i][j][1]]
    return out


def solve_exact(A, b):
    """Solve A c = b exactly (A: list of rows of Fractions, m x k, full column rank k), via Gaussian elimination;
    return c or None if inconsistent."""
    m, k = len(A), len(A[0])
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    piv_cols = []
    r = 0
    for col in range(k):
        p = next((i for i in range(r, m) if M[i][col] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][col]
        M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv_cols.append(col)
        r += 1
    for i in range(r, m):
        if M[i][k] != 0:
            return None
    c = [Fr(0)] * k
    for i, col in enumerate(piv_cols):
        c[col] = M[i][k]
    return c


def main():
    bases = configuration()
    rays = [a for B in bases for a in B]
    lines = {}
    for i, j in combinations(range(21), 2):
        p = cross_perp(rays[i], rays[j])
        lines.setdefault(line_key(p), p)
    L = list(lines.values())
    nl = len(L)
    orth = [frozenset(s for s in range(21) if inner(rays[s], v) == Z0) for v in L]
    # exact normalised projectors and their real coordinates
    Pex = []
    for v in L:
        n2 = qabs2(v[0]) + qabs2(v[1]) + qabs2(v[2])
        P = [[None] * 3 for _ in range(3)]
        for r in range(3):
            for c in range(3):
                t = qm(v[r], qc(v[c]))
                P[r][c] = (t[0] / n2, t[1] / n2)
        Pex.append(P)
    Cex = [real_coords_exact(P) for P in Pex]
    Cfl = np.array([[float(x) for x in c] for c in Cex]).T      # 9 x nl
    Iex = [Fr(1), Fr(1), Fr(1)] + [Fr(0)] * 6
    bfl = np.array([float(x) for x in Iex])
    ok_words = 0
    infeasible = []
    exact_fail = []
    supports = {}
    for word in product(range(3), repeat=7):
        S = frozenset(3 * x + o for x, o in enumerate(word))
        cand = [l for l in range(nl) if orth[l] & S]
        A = Cfl[:, cand]
        res = linprog(np.zeros(len(cand)), A_eq=A, b_eq=bfl, bounds=[(0, None)] * len(cand), method='highs')
        if res.status != 0:
            infeasible.append(word)
            continue
        x = res.x
        supp = [cand[i] for i in range(len(cand)) if x[i] > 1e-9]
        # exact re-solve on the support (reduce to an independent column set first)
        cols = []
        for l in supp:
            trial = cols + [l]
            Mx = np.array([[float(t) for t in Cex[q]] for q in trial]).T
            if np.linalg.matrix_rank(Mx, tol=1e-9) == len(trial):
                cols = trial
        Aex = [[Cex[l][r] for l in cols] for r in range(9)]
        c = solve_exact(Aex, Iex)
        good = c is not None and all(ci >= 0 for ci in c)
        if good:
            # explicit exact re-sum
            Ssum = [[Z0] * 3 for _ in range(3)]
            for ci, l in zip(c, cols):
                for r in range(3):
                    for cc in range(3):
                        Ssum[r][cc] = qa(Ssum[r][cc], (ci * Pex[l][r][cc][0], ci * Pex[l][r][cc][1]))
            good = all(Ssum[r][cc] == (Z1 if r == cc else Z0) for r in range(3) for cc in range(3))
            good = good and all(orth[l] & S for l in cols)
        if good:
            ok_words += 1
            supports[word] = [(l, str(ci)) for l, ci in zip(cols, c)]
        else:
            exact_fail.append(word)
    res = {'special_lines': nl, 'words': 3 ** 7, 'words_with_exact_special_line_decomposition_of_I': ok_words,
           'lp_infeasible_words': [list(w) for w in infeasible], 'exact_resolve_failed_words': [list(w) for w in exact_fail],
           'decomposition_w0_(0,1,1,1,1,1,1)': supports.get((0, 1, 1, 1, 1, 1, 1)),
           'decomposition_(0,0,0,0,1,1,2)': supports.get((0, 0, 0, 0, 1, 1, 2)),
           'max_support_size': max(len(v) for v in supports.values()) if supports else None}
    print(json.dumps(res, indent=1))
    json.dump({'summary': res, 'supports': {''.join(map(str, k)): v for k, v in supports.items()},
               'lines_zw_free_exact': [[[str(z[0]), str(z[1])] for z in v] for v in L]},
              open(sys.argv[1], 'w'), indent=0)


if __name__ == '__main__':
    main()
