#!/usr/bin/env python3
"""Standalone exact re-check (Python standard library only) of the W-emptiness
certificates in data/wcert_fourier.json for the Fourier phase-copy orbits.

Independent arithmetic: elements of Q(zeta), zeta = exp(2 pi i/12), are
polynomials in zeta of degree < 4 with Fraction coefficients, reduced modulo
the cyclotomic polynomial Phi_12(x) = x^4 - x^2 + 1 by polynomial division;
complex conjugation is zeta -> zeta^11.  A real element r of Q(zeta) equals
p + q sqrt3 with p = (r + sigma r)/2, where sigma: zeta -> zeta^5 fixes i and
sends sqrt3 = zeta + zeta^11 to -sqrt3; its sign is decided exactly.

For each certified orbit:
  1. the exact rays (standard basis vectors e_k, or flat vectors
     (zeta^n0, zeta^n1, zeta^n2)) form orthogonal bases (exact), and match
     the configuration file data/cfg_mubF6.json / data/cfg_mubF12_s3.json
     ray by ray, both directions (floating-point bookkeeping, tol 1e-9);
  2. each H_j (entries x + i y, x, y rational) is Hermitian, and its
     compression to the plane a^perp is PSD for every ray a of word w_j
     (plane basis u = conj(a) x e_k, v = conj(a) x conj(u); exact 2x2 test);
  3. -(sum_j H_j) is positive definite (exact leading principal minors).
Negative control: every certificate is re-checked with its word list rotated
(w_j paired with H_{j+1}); a rejection is expected.
Run: python3 -B verify_wcert_fourier.py
"""
import cmath
import json
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
PHI = [1, 0, -1, 0, 1]          # x^4 - x^2 + 1, low degree first


def red(p):
    p = list(p) + [Fraction(0)] * max(0, 4 - len(p))
    p = [Fraction(x) for x in p]
    for d in range(len(p) - 1, 3, -1):
        c = p[d]
        if c:
            # x^d = x^(d-4) * x^4 = x^(d-4) * (x^2 - 1)
            p[d] = Fraction(0)
            p[d - 2] += c
            p[d - 4] -= c
    return tuple(p[:4])


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mul(a, b):
    p = [Fraction(0)] * 7
    for i in range(4):
        if a[i]:
            for j in range(4):
                if b[j]:
                    p[i + j] += a[i] * b[j]
    return red(p)


def power(k):
    """zeta^k for any integer k."""
    k %= 12
    p = [Fraction(0)] * (k + 1)
    p[k] = Fraction(1)
    return red(p)


def galois(a, s):
    """zeta -> zeta^s (s coprime to 12)."""
    out = (Fraction(0),) * 4
    for k in range(4):
        if a[k]:
            out = add(out, tuple(a[k] * c for c in power(s * k)))
    return out


def conj(a):
    return galois(a, 11)


ZERO = (Fraction(0),) * 4
ONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
I_UNIT = power(3)


def rat(x):
    return (Fraction(x), Fraction(0), Fraction(0), Fraction(0))


def gauss(x, y):
    return add(rat(x), tuple(Fraction(y) * c for c in I_UNIT))


def is_zero(a):
    return all(x == 0 for x in a)


def sign_real(a):
    assert is_zero(sub(a, conj(a))), 'not real'
    s5 = galois(a, 5)
    pp = mul(rat(Fraction(1, 2)), add(a, s5))      # rational part
    qq = mul(rat(Fraction(1, 2)), sub(a, s5))      # q * sqrt3
    assert all(x == 0 for x in pp[1:]), 'rational part not rational'
    p = pp[0]
    sqrt3 = add(power(1), power(11))
    # qq = q * sqrt3  ->  q = (qq * sqrt3) / 3
    q3 = mul(qq, sqrt3)
    assert all(x == 0 for x in q3[1:])
    q = q3[0] / 3
    if p >= 0 and q >= 0:
        return 0 if (p == 0 and q == 0) else 1
    if p <= 0 and q <= 0:
        return -1
    d = p * p - 3 * q * q
    if p > 0:
        return (d > 0) - (d < 0)
    return (d < 0) - (d > 0)


def to_c(a):
    z = cmath.exp(2j * cmath.pi / 12)
    return sum(float(a[k]) * z ** k for k in range(4))


def ray(r):
    if r[0] == 'e':
        return [ONE if i == r[1] else ZERO for i in range(3)]
    return [power(n) for n in r[1]]


def herm(u, v):
    s = ZERO
    for a, b in zip(u, v):
        s = add(s, mul(conj(a), b))
    return s


def cross(a, b):
    return [sub(mul(a[1], b[2]), mul(a[2], b[1])), sub(mul(a[2], b[0]), mul(a[0], b[2])),
            sub(mul(a[0], b[1]), mul(a[1], b[0]))]


def plane(a):
    ac = [conj(x) for x in a]
    for k in range(3):
        e = [ONE if i == k else ZERO for i in range(3)]
        u = cross(ac, e)
        if not all(is_zero(x) for x in u):
            return u, cross(ac, [conj(x) for x in u])
    raise ValueError


def form(H, u, v):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(u[i]), H[i][j]), v[j]))
    return s


def check_cert(rb, Hs, words):
    S = [[ZERO] * 3 for _ in range(3)]
    for H, w in zip(Hs, words):
        if len(w) != len(rb):
            return False
        for i in range(3):
            for j in range(3):
                if H[i][j] != conj(H[j][i]):
                    return False
                S[i][j] = sub(S[i][j], H[i][j])
        for x, o in enumerate(w):
            a = rb[x][o]
            u, v = plane(a)
            assert is_zero(herm(a, u)) and is_zero(herm(a, v)) and is_zero(herm(u, v))
            p, q, r = form(H, u, u), form(H, v, v), form(H, u, v)
            det = sub(mul(p, q), mul(r, conj(r)))
            if sign_real(p) < 0 or sign_real(q) < 0 or sign_real(det) < 0:
                return False
    m1 = S[0][0]
    m2 = sub(mul(S[0][0], S[1][1]), mul(S[0][1], S[1][0]))
    m3 = add(sub(mul(S[0][0], sub(mul(S[1][1], S[2][2]), mul(S[1][2], S[2][1]))),
                 mul(S[0][1], sub(mul(S[1][0], S[2][2]), mul(S[1][2], S[2][0])))),
             mul(S[0][2], sub(mul(S[1][0], S[2][1]), mul(S[1][1], S[2][0]))))
    return all(sign_real(mm) > 0 for mm in (m1, m2, m3))


def main():
    certs = json.load(open(os.path.join(HERE, 'data', 'wcert_fourier.json')))
    cfg = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(HERE, 'data', f))):
            cfg[c['name']] = c['alice']
    n_ok = n_neg = n_fail = 0
    for name, c in sorted(certs.items()):
        if not c.get('ok'):
            continue
        rb = [[ray((r[0], r[1])) for r in B] for B in c['exact_rays']]
        for B in rb:
            for i in range(3):
                assert not is_zero(herm(B[i], B[i]))
                for j in range(i + 1, 3):
                    assert is_zero(herm(B[i], B[j])), name
        # bookkeeping against the configuration file
        flo = [[[complex(*z) for z in v] for v in B] for B in cfg[name]]

        def same(u, v):
            nu = sum(abs(x) ** 2 for x in u) ** .5
            nv = sum(abs(x) ** 2 for x in v) ** .5
            return abs(abs(sum(x.conjugate() * y for x, y in zip(u, v))) - nu * nv) < 1e-9 * nu * nv

        def bkey_match(B1, B2):
            return all(any(same(u, v) for v in B2) for u in B1) and all(any(same(u, v) for u in B1) for v in B2)
        exact_c = [[[to_c(x) for x in v] for v in B] for B in rb]
        distinct_flo = []
        for B in flo:
            if not any(bkey_match(B, D) for D in distinct_flo):
                distinct_flo.append(B)
        assert len(distinct_flo) == len(exact_c), name
        for B in exact_c:
            assert any(bkey_match(B, D) for D in distinct_flo), name
        for D in distinct_flo:
            assert any(bkey_match(B, D) for B in exact_c), name
        Hs = [[[gauss(Fraction(p), Fraction(q)) for p, q in row] for row in H] for H in c['H']]
        words = [tuple(w) for w in c['words']]
        if check_cert(rb, Hs, words):
            n_ok += 1
        else:
            n_fail += 1
            print('FAILED', name)
        if len(words) > 1:
            rot = words[1:] + words[:1]
            if not check_cert(rb, Hs, rot):
                n_neg += 1
    print('verified W-emptiness certificates:', n_ok, ' failed:', n_fail,
          ' negative controls rejected:', n_neg)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    main()
