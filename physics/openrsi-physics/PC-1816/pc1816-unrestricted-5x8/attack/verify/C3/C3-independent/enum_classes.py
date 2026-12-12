#!/usr/bin/env python3
"""Independent enumeration of 3x3 rational orthogonal matrices O = M/n with
denominator EXACTLY n (gcd(n, entries of M) = 1), for odd and even n in a range,
classified up to O ~ P1 O P2 with P1, P2 signed permutation matrices
(this covers det -1 too, since -I is a signed permutation).

Method (no quaternions, no floating point): brute-force all integer vectors of
norm n^2; take the first row in canonical form 0 <= v0 <= v1 <= v2 (every orbit
has such a representative: permute rows so any row is first, then sign/permute
columns); second row w ranges over all vectors of norm n^2 orthogonal to v;
third row = +-(v x w)/n when integral.  New orbit representatives get their
full orbit (all 48*48 images) recorded in a dict, so class membership of any
matrix (e.g. the track's seeds) is a dictionary lookup.

Then compares with the track's seed list data/seeds_real120.json:
every class with 5 <= n <= 119 must contain exactly one seed, and vice versa.
Usage: python enum_classes.py [nmax]
"""
import itertools
import json
import os
import sys
from math import gcd, isqrt
from collections import Counter

SEEDS = ('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/'
         'attack/povm/families/data/seeds_real120.json')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'enum_classes_result.json')

PERMS = list(itertools.permutations(range(3)))
SIGNS = list(itertools.product((1, -1), repeat=3))


def vecs(N2):
    out = []
    m = isqrt(N2)
    for x in range(-m, m + 1):
        r = N2 - x * x
        for y in range(-isqrt(r), isqrt(r) + 1):
            r2 = r - y * y
            z = isqrt(r2)
            if z * z == r2:
                out.append((x, y, z))
                if z:
                    out.append((x, y, -z))
    return out


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def orbit(M):
    """All P1 M P2 (P1,P2 signed perms). M is a 9-tuple, row-major."""
    R = [M[0:3], M[3:6], M[6:9]]
    res = set()
    for rp in PERMS:
        for cp in PERMS:
            base = [R[rp[i]][cp[j]] for i in range(3) for j in range(3)]
            for rs in SIGNS:
                for cs in SIGNS:
                    res.add(tuple(rs[k // 3] * cs[k % 3] * base[k] for k in range(9)))
    return res


def is_orth(M, n):
    R = [M[0:3], M[3:6], M[6:9]]
    for i in range(3):
        for j in range(3):
            s = sum(R[i][k] * R[j][k] for k in range(3))
            if s != (n * n if i == j else 0):
                return False
    return True


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 119
    cls_of = {}          # matrix tuple -> class id
    classes = []         # list of dicts {n, rep, orbit_size}
    for n in range(1, nmax + 1):
        V = vecs(n * n)
        canon = [v for v in V if 0 <= v[0] <= v[1] <= v[2]]
        cnt_new = 0
        for v in canon:
            for w in V:
                if v[0] * w[0] + v[1] * w[1] + v[2] * w[2]:
                    continue
                u = cross(v, w)
                if any(c % n for c in u):
                    continue
                u = tuple(c // n for c in u)
                for sg in (1, -1):
                    M = v + w + tuple(sg * c for c in u)
                    g = n
                    for c in M:
                        g = gcd(g, c)
                    if g != 1:
                        continue          # denominator is a proper divisor of n
                    if M in cls_of:
                        continue
                    assert is_orth(M, n)
                    orb = orbit(M)
                    cid = len(classes)
                    for X in orb:
                        assert X not in cls_of
                        cls_of[X] = cid
                    classes.append({'n': n, 'rep': list(M), 'orbit_size': len(orb)})
                    cnt_new += 1
    per_n = Counter(c['n'] for c in classes)
    total_mats = Counter()
    for c in classes:
        total_mats[c['n']] += c['orbit_size']
    print('classes per n:', dict(sorted(per_n.items())))
    print('O(3) matrices per n (sum of orbit sizes):', dict(sorted(total_mats.items())))

    # Compare with the track's seeds
    seeds = json.load(open(SEEDS))
    seed_cls = {}
    problems = []
    for idx, s in enumerate(seeds):
        M = tuple(x for row in s['int_matrix'] for x in row)
        n = s['n']
        if not is_orth(M, n):
            problems.append(('not orthogonal', idx))
            continue
        g = n
        for c in M:
            g = gcd(g, c)
        if g != 1:
            problems.append(('denominator not exactly n', idx, n, g))
        if M not in cls_of:
            problems.append(('seed not in any enumerated class', idx, n))
            continue
        cid = cls_of[M]
        if classes[cid]['n'] != n:
            problems.append(('n mismatch', idx, n, classes[cid]['n']))
        seed_cls.setdefault(cid, []).append(idx)
    dup = {cid: v for cid, v in seed_cls.items() if len(v) > 1}
    missing = [cid for cid, c in enumerate(classes) if cid not in seed_cls and 5 <= c['n'] <= 119]
    in_range = [cid for cid, c in enumerate(classes) if 5 <= c['n'] <= 119]
    print('classes with 5<=n<=119:', len(in_range))
    print('classes with n==3:', per_n.get(3, 0), '; n==1:', per_n.get(1, 0),
          '; even n present:', sorted(k for k in per_n if k % 2 == 0))
    print('seeds:', len(seeds), 'problems:', problems)
    print('classes containing >1 seed:', dup)
    print('classes (5<=n<=119) with no seed:', [(cid, classes[cid]['n'], classes[cid]['rep']) for cid in missing])
    res = {'nmax': nmax, 'classes_per_n': {str(k): v for k, v in sorted(per_n.items())},
           'matrices_per_n': {str(k): v for k, v in sorted(total_mats.items())},
           'n_classes_5_119': len(in_range), 'seed_problems': problems,
           'classes_with_multiple_seeds': {str(k): v for k, v in dup.items()},
           'classes_without_seed': [{'cid': cid, 'n': classes[cid]['n'], 'rep': classes[cid]['rep']} for cid in missing],
           'seed_to_class': {str(i): cid for cid, v in seed_cls.items() for i in v},
           'classes': classes}
    json.dump(res, open(OUT, 'w'), indent=1)
    print('wrote', OUT)


if __name__ == '__main__':
    main()
