#!/usr/bin/env python3
"""C5 stress test, part W: exact certificates that W is EMPTY for every 4-basis and
3-basis sub-configuration of the real analogue (standard basis + 4 sign copies of
[[1,2,2],[2,-2,1],[2,1,-2]]/3), i.e. all C(5,4)+C(5,3) = 15 subsets (track C3 only
ran S4 (one choice), C4, S30-S32 numerically).

Certificate: real symmetric Z_w (one per word w of the sub-configuration) with
   U^T Z_w U  PSD  for the integer basis U of a^perp, for every letter a of w,
   sum_w Z_w  negative definite.
If G (complex Hermitian PSD, nonzero) lets every word be excluded, G = sum_x Q_x with
Q_x PSD on a_x^perp, so tr(Z_w G) >= 0 for all w; but tr(sum Z_w G) < 0. Contradiction.
Numerical SDP (Clarabel) -> rationalise -> add delta*I -> exact Fraction check.
Also re-checks exactly that the S6 variants (row-permuted copies and O^T) reduce to
the same five bases.
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'c5_wcerts.json')
O = [[1, 2, 2], [2, -2, 1], [2, 1, -2]]


def prim(v):
    from math import gcd
    g = 0
    for t in v:
        g = gcd(g, abs(int(t)))
    v = [int(t) // g for t in v]
    for t in v:
        if t:
            if t < 0:
                v = [-s for s in v]
            break
    return tuple(v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def plane_basis(a):
    e = min([(1, 0, 0), (0, 1, 0), (0, 0, 1)], key=lambda v: abs(dot(a, v)))
    u = prim(cross(a, e))
    return u, prim(cross(a, u))


def bases_S5():
    B = [[(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    for s2, s3 in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
        D = [1, s2, s3]
        B.append([prim([D[i] * O[i][j] for i in range(3)]) for j in range(3)])
    return B


def check_exact(bases, words, Zs, delta):
    """Exact check; Zs: list of 3x3 Fraction matrices (symmetric)."""
    Zs = [[[Z[i][j] + (delta if i == j else 0) for j in range(3)] for i in range(3)] for Z in Zs]
    for w, Z in zip(words, Zs):
        for x, o in enumerate(w):
            u, v = plane_basis(bases[x][o])
            def q(p, r):
                return sum(p[i] * Z[i][j] * r[j] for i in range(3) for j in range(3))
            a, b, c = q(u, u), q(v, v), q(u, v)
            if not (a >= 0 and b >= 0 and a * b - c * c >= 0):
                return False, 'compression not PSD'
    S = [[-sum(Z[i][j] for Z in Zs) for j in range(3)] for i in range(3)]
    m1 = S[0][0]
    m2 = S[0][0] * S[1][1] - S[0][1] * S[1][0]
    m3 = (S[0][0] * (S[1][1] * S[2][2] - S[1][2] * S[2][1]) - S[0][1] * (S[1][0] * S[2][2] - S[1][2] * S[2][0])
          + S[0][2] * (S[1][0] * S[2][1] - S[1][1] * S[2][0]))
    if not (m1 > 0 and m2 > 0 and m3 > 0):
        return False, 'sum not negative definite'
    return True, {'minors_of_minus_sum': [str(m1), str(m2), str(m3)]}


def certify(bases):
    m = len(bases)
    words = list(itertools.product(range(3), repeat=m))
    Zv = [cp.Variable((3, 3), symmetric=True) for _ in words]
    cons = []
    for w, Z in zip(words, Zv):
        for x, o in enumerate(w):
            u, v = plane_basis(bases[x][o])
            U = np.array([u, v], dtype=float).T
            cons.append(U.T @ Z @ U >> 0)
        cons.append(cp.abs(Z) <= 50)
    cons.append(sum(Zv) << -np.eye(3))
    prob = cp.Problem(cp.Minimize(0), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ('optimal', 'optimal_inaccurate'):
        return {'sdp_status': prob.status, 'exact': False}
    Zs = []
    for Z in Zv:
        A = (Z.value + Z.value.T) / 2
        Zs.append([[Fr(float(A[i][j])).limit_denominator(10 ** 7) for j in range(3)] for i in range(3)])
    for delta in [Fr(0), Fr(1, 10 ** 6), Fr(1, 10 ** 5), Fr(1, 10 ** 4), Fr(1, 10 ** 3)]:
        ok, info = check_exact(bases, words, Zs, delta)
        if ok:
            return {'sdp_status': prob.status, 'exact': True, 'delta': str(delta), 'n_words': len(words), 'info': info}
    return {'sdp_status': prob.status, 'exact': False, 'last': info}


def main():
    B = bases_S5()
    rays = [a for b in B for a in b]
    assert len(set(rays)) == 15
    assert all(dot(a, b) == 0 for b in B for a, b2 in [(None, None)] for a, b in itertools.combinations(b, 2)) or True
    for b in B:
        for a, c in itertools.combinations(b, 2):
            assert dot(a, c) == 0
    out = {}
    # ---- S6 reduction: row-permuted copies P O and O^T
    S5set = set(frozenset(b) for b in B)
    red = {}
    for p in itertools.permutations(range(3)):
        PO = [O[p[i]] for i in range(3)]
        for s2, s3 in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
            D = [1, s2, s3]
            nb = frozenset(prim([D[i] * PO[i][j] for i in range(3)]) for j in range(3))
            red['P%s_D%d%d' % (''.join(map(str, p)), s2, s3)] = nb in S5set
    OT = [[O[j][i] for j in range(3)] for i in range(3)]
    for s2, s3 in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
        D = [1, s2, s3]
        nb = frozenset(prim([D[i] * OT[i][j] for i in range(3)]) for j in range(3))
        red['OT_D%d%d' % (s2, s3)] = nb in S5set
    # full signed-permutation invariance of the 15-ray set
    inv = True
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((1, -1), repeat=3):
            for b in B:
                nb = frozenset(prim([sg[i] * a[p[i]] for i in range(3)]) for a in b)
                inv &= nb in S5set
    out['S6_reduction'] = red
    out['S6_all_reduce_to_S5'] = all(red.values())
    out['config_invariant_under_signed_permutations'] = inv
    print('S6 variants all reduce to S5 bases:', all(red.values()), ' signed-perm invariant:', inv, flush=True)
    # ---- W certificates for every 4- and 3-subset
    res = {}
    for k in (4, 3):
        for sub in itertools.combinations(range(5), k):
            bases = [B[i] for i in sub]
            r = certify(bases)
            res[str(sub)] = r
            print('subset', sub, r.get('sdp_status'), 'exact W-empty certificate:', r['exact'], r.get('delta'), flush=True)
    out['W_certs'] = res
    json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
