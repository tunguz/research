#!/usr/bin/env python3
"""INDEPENDENT exact re-check of the track-N W-emptiness certificates (N1 audit).

Written from scratch (does not import verify_wempty.py or any track-N code).
Different arithmetic and a different PSD test from verify_wempty.py:

  * one field for all libraries: K = Q(i, sqrt3); an element is a 4-tuple of
    Python ints (a, b, c, d) = a + b*s + c*i + d*i*s, s = sqrt(3), after
    clearing denominators (rays scaled by 2, each certificate scaled by a
    positive common multiple L of its denominators; positive scalings do not
    change any of the sign conditions below);
  * library rebuilt in exact arithmetic (values x2), compared against the
    floating-point library of search/library_sweep.py: same number of rays,
    ray k proportional to float ray k, identical list of bases;
  * PSD on a^perp is tested as: Kmat = M H M >= 0 with M = (a^dag a) I - a a^dag
    (Hermitian, range a^perp), via ALL seven principal minors >= 0
    (Hermitian PSD criterion), plus the sanity checks Kmat a = 0, det Kmat = 0;
  * -(sum H) > 0 via ALL seven principal minors > 0.
Real elements a + b*sqrt3 get an exact sign test.

Semantics of stored entries (from the certificate file's own description and
verify_wempty.py's docstring): e57 [p,q] = p + q*omega, omega = (-1+i*sqrt3)/2;
real2, gauss2, u12: [p,q] = p + q*i.

Usage: indep_check.py [--start k --step n] (sharding) ; writes indep_<shard>.json
"""
import argparse
import itertools
import json
import os
import sys
import time
from fractions import Fraction
from math import gcd

AN = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
OUT = os.path.dirname(os.path.abspath(__file__))

ZERO = (0, 0, 0, 0)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a * e + 3 * b * f - c * g - 3 * d * h,
            a * f + b * e - c * h - d * g,
            a * g + c * e + 3 * b * h + 3 * d * f,
            a * h + d * e + b * g + c * f)


def conj(x):
    return (x[0], x[1], -x[2], -x[3])


def scal(k, x):
    return (k * x[0], k * x[1], k * x[2], k * x[3])


def isreal(x):
    return x[2] == 0 and x[3] == 0


def sign_real(x):
    """exact sign of a + b*sqrt3 (x real)."""
    assert isreal(x), x
    a, b = x[0], x[1]
    if a >= 0 and b >= 0:
        return 0 if (a == 0 and b == 0) else 1
    if a <= 0 and b <= 0:
        return -1
    # opposite signs: compare a^2 with 3 b^2
    if a > 0:      # b < 0
        t = a * a - 3 * b * b
        return 1 if t > 0 else (-1 if t < 0 else 0)
    t = 3 * b * b - a * a   # a < 0 < b
    return 1 if t > 0 else (-1 if t < 0 else 0)


def tocomplex(x):
    s = 3 ** 0.5
    return complex(x[0] + x[1] * s, x[2] + x[3] * s)


# ---- library values, times 2, in the order of search/library_sweep.py ----
def lib_values2(lib):
    if lib == 'e57':
        # exp(2 pi i k/6), k = 0..5, times 2: 2, 1+i s, -1+i s, -2, -1-i s, 1-i s
        vals = [(2, 0, 0, 0), (1, 0, 0, 1), (-1, 0, 0, 1), (-2, 0, 0, 0), (-1, 0, 0, -1), (1, 0, 0, -1)]
    elif lib == 'u12':
        # exp(2 pi i k/12) = cos + i sin, times 2: cos*2 in {2, s, 1, 0, -1, -s, -2, ...}
        c2 = [(2, 0), (0, 1), (1, 0), (0, 0), (-1, 0), (0, -1), (-2, 0), (0, -1), (-1, 0), (0, 0), (1, 0), (0, 1)]
        s2 = [(0, 0), (1, 0), (0, 1), (2, 0), (0, 1), (1, 0), (0, 0), (-1, 0), (0, -1), (-2, 0), (0, -1), (-1, 0)]
        vals = [(c[0], c[1], s_[0], s_[1]) for c, s_ in zip(c2, s2)]
    elif lib == 'gauss2':
        vals = [(2, 0, 0, 0), (-2, 0, 0, 0), (0, 0, 2, 0), (0, 0, -2, 0),
                (2, 0, 2, 0), (2, 0, -2, 0), (-2, 0, 2, 0), (-2, 0, -2, 0)]
    elif lib == 'real2':
        vals = [(2, 0, 0, 0), (-2, 0, 0, 0), (4, 0, 0, 0), (-4, 0, 0, 0)]
    else:
        raise ValueError(lib)
    return [ZERO] + vals


def hdot(u, v):
    s = ZERO
    for x, y in zip(u, v):
        s = add(s, mul(conj(x), y))
    return s


def prop(u, v):
    for i in range(3):
        for j in range(i + 1, 3):
            if sub(mul(u[i], v[j]), mul(u[j], v[i])) != ZERO:
                return False
    return True


def build_library(lib):
    vals = lib_values2(lib)
    rays = []
    for v in itertools.product(vals, repeat=3):
        if all(x == ZERO for x in v):
            continue
        if not any(prop(v, r) for r in rays):
            rays.append(tuple(v))
    n = len(rays)
    orth = [[hdot(rays[i], rays[j]) == ZERO for j in range(n)] for i in range(n)]
    bases = [(i, j, k) for i in range(n) for j in range(i + 1, n) if orth[i][j]
             for k in range(j + 1, n) if orth[i][k] and orth[j][k]]
    return rays, bases


def compare_with_library_sweep(lib, rays, bases):
    import numpy as np
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import library_sweep as LS
    R = LS.library(lib)
    B = LS.bases_of(R)
    ok = (len(R) == len(rays)) and (list(map(tuple, B)) == bases)
    worst = 0.0
    for a, e in zip(R, rays):
        v = np.array([tocomplex(x) for x in e])
        v = v / np.linalg.norm(v)
        worst = max(worst, abs(abs(np.vdot(a, v)) - 1))
    ok = ok and worst < 1e-12
    return {'lib': lib, 'rays_exact': len(rays), 'rays_float': len(R), 'bases_exact': len(bases),
            'bases_float': len(B), 'bases_equal': list(map(tuple, B)) == bases, 'worst_overlap_dev': worst, 'ok': bool(ok)}


def proj_M(a):
    n = hdot(a, a)
    assert isreal(n) and sign_real(n) > 0
    M = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            t = mul(a[i], conj(a[j]))
            M[i][j] = sub(n, t) if i == j else scal(-1, t)
    return M


def matmul(A, B):
    return [[add(add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j])), mul(A[i][2], B[2][j])) for j in range(3)] for i in range(3)]


def det2(A, i, j):
    return sub(mul(A[i][i], A[j][j]), mul(A[i][j], A[j][i]))


def det3(A):
    return add(sub(mul(A[0][0], det2(A, 1, 2)),
                   mul(A[0][1], sub(mul(A[1][0], A[2][2]), mul(A[1][2], A[2][0])))),
               mul(A[0][2], sub(mul(A[1][0], A[2][1]), mul(A[1][1], A[2][0]))))


def principal_minors(A):
    return [A[0][0], A[1][1], A[2][2], det2(A, 0, 1), det2(A, 0, 2), det2(A, 1, 2), det3(A)]


def parse_entry(lib, p, q):
    """returns (Fraction a, b, c, d) of p + q*tau in basis 1, s, i, i s."""
    p, q = Fraction(p), Fraction(q)
    if lib == 'e57':
        # p + q*omega = (p - q/2) + (q/2) i s
        return (p - q / 2, Fraction(0), Fraction(0), q / 2)
    return (p, Fraction(0), q, Fraction(0))


def lcm(a, b):
    return a * b // gcd(a, b)


def check_cert(c, lib_data):
    lib = c['lib']
    rays, bases, Ms = lib_data[lib]
    idx = c['idx']
    m = len(idx)
    assert len(set(idx)) == m and all(0 <= b < len(bases) for b in idx)
    words, Hs = c['words'], c['H']
    assert len(words) == len(Hs) >= 1
    Hf = [[[parse_entry(lib, p, q) for p, q in row] for row in H] for H in Hs]
    L = 1
    for H in Hf:
        for row in H:
            for e in row:
                for t in e:
                    L = lcm(L, t.denominator)
    Hi = []
    for H in Hf:
        Hi.append([[tuple(int(t * L) for t in e) for e in row] for row in H])
    stats = {'min_rank_slack': None}
    S = [[ZERO] * 3 for _ in range(3)]
    for w, H in zip(words, Hi):
        assert len(w) == m and all(o in (0, 1, 2) for o in w)
        for i in range(3):
            for j in range(3):
                assert H[i][j] == conj(H[j][i]), 'not Hermitian'
                S[i][j] = sub(S[i][j], H[i][j])
        for x in range(m):
            r = bases[idx[x]][w[x]]
            M = Ms[r]
            Kmat = matmul(matmul(M, H), M)
            a = rays[r]
            # sanity: Kmat a = 0 and Kmat Hermitian
            for i in range(3):
                assert add(add(mul(Kmat[i][0], a[0]), mul(Kmat[i][1], a[1])), mul(Kmat[i][2], a[2])) == ZERO
                for j in range(3):
                    assert Kmat[i][j] == conj(Kmat[j][i])
            pm = principal_minors(Kmat)
            assert pm[6] == ZERO
            for v in pm:
                if sign_real(v) < 0:
                    return False, ('not PSD on a^perp', list(w), x)
    for v in principal_minors(S):
        if sign_real(v) <= 0:
            return False, ('-(sum H) not PD',)
    return True, None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--start', type=int, default=0)
    ap.add_argument('--step', type=int, default=1)
    ap.add_argument('--file', default=os.path.join(AN, 'results/wcerts.json'))
    ap.add_argument('--tag', default='main')
    args = ap.parse_args()
    t0 = time.time()
    data = json.load(open(args.file))
    certs = data['certificates'] if isinstance(data, dict) else data
    libs = sorted(set(c['lib'] for c in certs))
    lib_data = {}
    libcmp = []
    for lib in libs:
        rays, bases = build_library(lib)
        libcmp.append(compare_with_library_sweep(lib, rays, bases))
        print(libcmp[-1], flush=True)
        Ms = [proj_M(a) for a in rays]
        lib_data[lib] = (rays, bases, Ms)
    mine = certs[args.start::args.step]
    nok = 0
    bad = []
    from collections import Counter
    cnt = Counter()
    for k, c in enumerate(mine):
        ok, why = check_cert(c, lib_data)
        if ok:
            nok += 1
            cnt['%s_%d' % (c['lib'], len(c['idx']))] += 1
        else:
            bad.append([c['lib'], c['idx'], why])
        if (k + 1) % 500 == 0:
            print(k + 1, 'checked', nok, 'ok', '%.0fs' % (time.time() - t0), flush=True)
    res = {'file': args.file, 'shard': [args.start, args.step], 'n': len(mine), 'ok': nok, 'bad': bad,
           'by_lib_m': dict(cnt), 'library_comparison': libcmp, 'time_s': round(time.time() - t0, 1)}
    json.dump(res, open(os.path.join(OUT, 'indep_%s_%d_%d.json' % (args.tag, args.start, args.step)), 'w'), indent=1)
    print('RESULT', json.dumps({k: res[k] for k in ('n', 'ok', 'by_lib_m', 'time_s')}), 'bad', len(bad), flush=True)


if __name__ == '__main__':
    main()
