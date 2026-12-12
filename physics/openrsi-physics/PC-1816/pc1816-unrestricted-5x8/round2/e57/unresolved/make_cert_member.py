#!/usr/bin/env python3
"""Build cert_member.json: for EVERY one of the 729 Alice words an exact Bob
POVM at G = I that excludes it, i.e. vectors v_k (special lines, each
orthogonal to some ray of the word, entries in Z[sqrt(-3)]) and positive
rationals c_k with sum_k c_k v_k v_k^dag = I.  Found as an LP vertex (HiGHS)
and then solved exactly on its support (Fractions).  With Part II this gives
W = {I/3} exactly (Part IV of verify_e1.py).  The 18 words of the orbit of
(0,0,0,1,0,0) have no line-only decomposition (they are tight at I/3); run
member_tight.py afterwards, which adds them using exact kernel vectors of
their tight duals.
Usage: make_cert_member.py [out.json] ; member_tight.py"""
import json
import os
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_e1 as V  # noqa: E402
from make_cert_I import BASES  # noqa: E402

S3 = np.sqrt(3.0)


def cval(a):
    return a[0] + 1j * S3 * a[1]


def outer_vec(v):
    """real 9-vector of v v^dag (exact integers): diag, Re upper, Im upper / sqrt3 (as pairs)."""
    M = [[V.mul(v[i], V.cj(v[j])) for j in range(3)] for i in range(3)]
    # entries are p + q sqrt(-3); Hermitian: diag real (q = 0)
    return [M[0][0][0], M[1][1][0], M[2][2][0],
            M[0][1][0], M[0][1][1], M[0][2][0], M[0][2][1], M[1][2][0], M[1][2][1]]


def solve_exact(A, b):
    """Exact solution of A x = b (A: list of rows of Fractions, consistent, full column rank)."""
    m, n = len(A), len(A[0])
    M = [list(map(Fraction, A[i])) + [Fraction(b[i])] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(n):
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
        piv_cols.append(c)
        r += 1
        if r == m:
            break
    for i in range(r, m):
        if M[i][n] != 0:
            return None
    if len(piv_cols) < n:
        return None
    x = [Fraction(0)] * n
    for i, c in enumerate(piv_cols):
        x[c] = M[i][n]
    return x


def main(out):
    t0 = time.time()
    cfg = V.build(BASES)
    gens, words, rays = cfg['gens'], cfg['words'], cfg['rays']
    lines = [(g[1][0], g[2]) for g in gens if g[0] == 'line']
    bI = [1, 1, 1, 0, 0, 0, 0, 0, 0]
    rng = np.random.default_rng(3)
    items = []
    nfail = 0
    for wi, w in enumerate(words):
        cand = [v for v, msk in lines if (msk >> wi) & 1]
        A = np.array([outer_vec(v) for v in cand], dtype=float).T          # 9 x n (pairs coordinates)
        sol = None
        for attempt in range(6):
            cost = rng.random(len(cand)) if attempt else np.ones(len(cand))
            res = linprog(cost, A_eq=A, b_eq=np.array(bI, float), bounds=(0, None), method='highs-ds')
            if res.status != 0:
                break
            supp = [k for k in range(len(cand)) if res.x[k] > 1e-9]
            Ae = [[outer_vec(cand[k])[r] for k in supp] for r in range(9)]
            x = solve_exact(Ae, bI)
            if x is not None and all(t > 0 for t in x):
                sol = [(cand[k], x[i]) for i, k in enumerate(supp)]
                break
        if sol is None:
            nfail += 1
            print('word', w, 'no exact line decomposition found', flush=True)
            continue
        items.append({'word': list(w), 'terms': [[[list(c) for c in v], str(cf)] for v, cf in sol]})
        if wi % 100 == 0:
            print('  %d/%d words, fails %d  %.0fs' % (wi, len(words), nfail, time.time() - t0), flush=True)
    print('done: %d words with exact decompositions, %d failures  %.0fs' % (len(items), nfail, time.time() - t0), flush=True)
    json.dump({'description': 'E57 six-basis orbit [10,11,12,14,16,19]: for every Alice word an exact Bob POVM at '
                              'G = I excluding it (Part IV of verify_e1.py): vectors v (entries [p,q] = p + q*sqrt(-3)) '
                              'each orthogonal to a ray of the word, rational weights c > 0, sum c v v^dag = I.',
               'bases': BASES, 'basis_library_indices': [10, 11, 12, 14, 16, 19], 'words': items}, open(out, 'w'))


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert_member.json'))
