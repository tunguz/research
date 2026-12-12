#!/usr/bin/env python3
"""Exact 'sign-orbit triangle' obstruction for the Cabello-type family
   std basis + all four coordinate-sign copies diag(1,+-1,+-1) O.

Lemma (proved in REPORT.md).  Let o be a column of O and k a coordinate,
{i,j} the other two.  Let G >= 0 be any Alice-side marginal operator (steering
picture) with diagonal g.  If
        |o_k| sqrt(g_k)  >  |o_i| sqrt(g_i) + |o_j| sqrt(g_j),
then the Alice word  w = (e_k ; D_1 o, D_2 o, D_3 o, D_4 o)  (std answer k,
column o in every sign copy) cannot be excluded by any Bob POVM at G.
(Certificate: a diagonal H, negative only at k, PSD on e_k^perp and on every
(D_s o)^perp, with tr(G H) < 0.)

Consequently, if the closed polyhedral region
   P(O) = { x >= 0, x1+x2+x3 = 1 : |o_k| x_k <= |o_i| x_i + |o_j| x_j  for all columns o, all k }
is EMPTY, then for every state some word is unexcludable: W = empty, i.e. no
perfect game for ANY state with ANY number of Bob POVM settings.

Exact test for integer |O| (real rational seeds): enumerate the vertices of
P(O) with fractions.  For complex seeds the |o_l| are square roots of
rationals; we test numerically and report it as numerical.
"""
import itertools
import json
import sys
from fractions import Fraction

import numpy as np


def solve3(A, b):
    """Exact 3x3 solve with Fractions; None if singular."""
    M = [[Fraction(x) for x in row] + [Fraction(bb)] for row, bb in zip(A, b)]
    n = 3
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[r][3] / M[r][r] for r in range(n)]


def constraints(absO):
    """Rows a with a.x <= 0 (triangle constraints) and -x_l <= 0."""
    rows = []
    for j in range(3):
        o = [absO[l][j] for l in range(3)]
        for k in range(3):
            a = [-o[l] for l in range(3)]
            a[k] = o[k]
            rows.append(a)
    for l in range(3):
        a = [0, 0, 0]
        a[l] = -1
        rows.append(a)
    return rows


def region_vertices(absO):
    rows = constraints(absO)
    verts = []
    for r1, r2 in itertools.combinations(range(len(rows)), 2):
        x = solve3([rows[r1], rows[r2], [1, 1, 1]], [0, 0, 1])
        if x is None:
            continue
        if all(sum(Fraction(a) * xx for a, xx in zip(row, x)) <= 0 for row in rows):
            if x not in verts:
                verts.append(x)
    return verts


def numeric_region_empty(absO):
    from scipy.optimize import linprog
    rows = constraints(absO)
    res = linprog(np.zeros(3), A_ub=np.array(rows, dtype=float), b_ub=np.zeros(len(rows)) + 1e-12,
                  A_eq=np.ones((1, 3)), b_eq=[1], bounds=[(0, None)] * 3, method='highs')
    return res.status == 2   # infeasible


def main():
    seeds = json.load(open(sys.argv[1]))
    out = []
    for i, s in enumerate(seeds):
        if 'int_matrix' in s:
            absO = [[abs(int(x)) for x in row] for row in s['int_matrix']]
            V = region_vertices(absO)
            rec = {'index': i, 'n': s['n'], 'int_matrix': s['int_matrix'], 'exact': True,
                   'region_empty': len(V) == 0, 'vertices': [[str(v) for v in x] for x in V]}
        else:
            M = np.array([[complex(*z) for z in row] for row in s['matrix']])
            absO = np.abs(M).tolist()
            rec = {'index': i, 'k': s.get('k'), 'exact': False, 'region_empty': bool(numeric_region_empty(absO)),
                   'abs2': np.round(np.abs(M) ** 2, 6).tolist()}
        out.append(rec)
    n_empty = sum(1 for r in out if r['region_empty'])
    print('seeds', len(out), 'region empty (W empty for S5)', n_empty)
    for r in out:
        if not r['region_empty']:
            print('NOT covered:', r.get('n', r.get('k')), r.get('int_matrix', r.get('abs2')), r.get('vertices', ''))
    if len(sys.argv) > 2:
        json.dump(out, open(sys.argv[2], 'w'), indent=0)


if __name__ == '__main__':
    main()
