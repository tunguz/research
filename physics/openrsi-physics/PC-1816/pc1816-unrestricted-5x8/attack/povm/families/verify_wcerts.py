#!/usr/bin/env python3
"""Standard-library exact re-check of the W-emptiness certificates for the
real sign family  {std} u {diag(1,+-1,+-1) O}  (track C3).

For every certified seed:
  1. rebuild the Alice bases from the seed's integer matrix n*O (data/seeds_real120.json)
     and check that the certificate's integer bases are exactly these bases
     (as sets of rays, after removing duplicate bases);
  2. check each n*O is orthogonal (M M^T = n^2 I) with integer entries;
  3. check every H_j is symmetric rational, PSD on the plane perpendicular to
     each ray of word w_j (exact 2x2 compressions with integer plane bases),
     and that -(sum_j H_j) is positive definite (leading minors).
Then no perfect game exists with these Alice bases for ANY shared state and
ANY number of Bob settings with arbitrary finite POVMs (see wcert.py docstring).
Run:  python3 -B verify_wcerts.py
"""
import json
import os
import re
from fractions import Fraction
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def perp_basis(a):
    for k in range(3):
        e = [0, 0, 0]
        e[k] = 1
        u = cross(a, e)
        if any(u):
            return u, cross(a, u)
    raise ValueError


def ray_key(v):
    from math import gcd
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    v = [x // g for x in v]
    i = next(i for i, x in enumerate(v) if x)
    if v[i] < 0:
        v = [-x for x in v]
    return tuple(v)


def basis_key(B):
    return tuple(sorted(ray_key(v) for v in B))


def family_bases(M):
    bases = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]]]
    for s, t in product((1, -1), repeat=2):
        d = (1, s, t)
        bases.append([[d[i] * M[i][j] for i in range(3)] for j in range(3)])
    out, seen = [], set()
    for B in bases:
        k = basis_key(B)
        if k not in seen:
            seen.add(k)
            out.append(B)
    return out


def psd2(a, b, c):
    return a >= 0 and c >= 0 and a * c - b * b >= 0


def compress(H, u, v):
    Hu = [sum(H[i][j] * u[j] for j in range(3)) for i in range(3)]
    Hv = [sum(H[i][j] * v[j] for j in range(3)) for i in range(3)]
    return dot(u, Hu), dot(u, Hv), dot(v, Hv)


def posdef3(M):
    m1 = M[0][0]
    m2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m3 = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
          + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    return m1 > 0 and m2 > 0 and m3 > 0


def main():
    seeds = json.load(open(os.path.join(HERE, 'data', 'seeds_real120.json')))
    certs = json.load(open(os.path.join(HERE, 'data', 'wcert_cfg_real_S5_W.json')))
    ok = 0
    ns = []
    for name, c in sorted(certs.items()):
        assert c.get('ok'), name
        idx = int(re.match(r'real(\d+)_(\d+):S5', name).group(2))
        s = seeds[idx]
        M, n = s['int_matrix'], s['n']
        assert int(re.match(r'real(\d+)_', name).group(1)) == n
        for i in range(3):
            for j in range(3):
                assert sum(M[i][k] * M[j][k] for k in range(3)) == (n * n if i == j else 0)
        fam = family_bases(M)
        ib = c['int_bases']
        assert sorted(basis_key(B) for B in fam) == sorted(basis_key(B) for B in ib), name
        Hs = [[[Fraction(z) for z in row] for row in H] for H in c['H']]
        S = [[Fraction(0)] * 3 for _ in range(3)]
        for H, w in zip(Hs, c['words']):
            assert len(w) == len(ib)
            for i in range(3):
                for j in range(3):
                    assert H[i][j] == H[j][i]
                    S[i][j] -= H[i][j]
            for x, o in enumerate(w):
                a = ib[x][o]
                u, v = perp_basis(a)
                assert dot(u, a) == 0 and dot(v, a) == 0 and any(cross(u, v))
                assert psd2(*compress(H, u, v)), (name, w, x)
        assert posdef3(S), name
        ok += 1
        ns.append(n)
    print('verified W-emptiness certificates:', ok, 'seeds; denominators', min(ns), '..', max(ns))
    return ok


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    main()
