"""Exact arithmetic in Q(omega), omega = exp(2 pi i/3), as pairs (p, q) = p + q*omega
with Fraction p, q; exact Z6c configurations rebuilt from the Eisenstein seeds.

Used by the certificate GENERATORS (cert_gen.py).  The standalone verifier
(verify_certs.py) has its own independent arithmetic (Q(sqrt(-3))).
"""
from fractions import Fraction as F

import numpy as np

OMEGA = np.exp(2j * np.pi / 3)
ZERO = (F(0), F(0))
ONE = (F(1), F(0))
# z = exp(i pi/3) = 1 + omega; its powers
ZPOW = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]


def q(p, qq=0):
    return (F(p), F(qq))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def neg(x):
    return (-x[0], -x[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def conj(x):
    return (x[0] - x[1], -x[1])


def is_zero(x):
    return x[0] == 0 and x[1] == 0


def to_c(x):
    return complex(float(x[0])) + float(x[1]) * OMEGA


def from_c(z, den):
    """Round complex z to Q(omega) with denominator <= den."""
    qq = 2 * z.imag / np.sqrt(3)
    p = z.real + qq / 2
    return (F(p).limit_denominator(den), F(qq).limit_denominator(den))


def hdot(x, y):
    s = ZERO
    for a, b in zip(x, y):
        s = add(s, mul(conj(a), b))
    return s


def cross(a, b):
    return [sub(mul(a[1], b[2]), mul(a[2], b[1])), sub(mul(a[2], b[0]), mul(a[0], b[2])),
            sub(mul(a[0], b[1]), mul(a[1], b[0]))]


def vconj(v):
    return [conj(t) for t in v]


def same_ray(a, b):
    return all(is_zero(t) for t in cross(a, b))


def perp(a, b):
    """conj(a x b): orthogonal (Hermitian) to both a and b; zero iff a ~ b."""
    return vconj(cross(a, b))


def plane(a):
    ac = vconj(a)
    for k in range(3):
        e = [ONE if i == k else ZERO for i in range(3)]
        u = cross(ac, e)
        if not all(is_zero(t) for t in u):
            v = cross(ac, vconj(u))
            return u, v
    raise ValueError('zero ray')


def form(H, u, v):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(u[i]), H[i][j]), v[j]))
    return s


def psd2(H, u, v, strict=False):
    a = form(H, u, u)
    c = form(H, v, v)
    b = form(H, u, v)
    det = sub(mul(a, c), mul(b, conj(b)))
    assert a[1] == 0 and c[1] == 0 and det[1] == 0
    if strict:
        return a[0] > 0 and c[0] > 0 and det[0] > 0
    return a[0] >= 0 and c[0] >= 0 and det[0] >= 0


def posdef3(M):
    m1 = M[0][0]
    m2 = sub(mul(M[0][0], M[1][1]), mul(M[0][1], M[1][0]))
    m3 = add(sub(mul(M[0][0], sub(mul(M[1][1], M[2][2]), mul(M[1][2], M[2][1]))),
                 mul(M[0][1], sub(mul(M[1][0], M[2][2]), mul(M[1][2], M[2][0])))),
             mul(M[0][2], sub(mul(M[1][0], M[2][1]), mul(M[1][1], M[2][0]))))
    for x in (m1, m2, m3):
        assert x[1] == 0
    return m1[0] > 0 and m2[0] > 0 and m3[0] > 0


def trace(H):
    return add(add(H[0][0], H[1][1]), H[2][2])


# ------------------------------------------------------------- exact configs
def ring_elements(n):
    out = []
    L = int(2 * np.sqrt(n)) + 2
    for x in range(-L, L + 1):
        for y in range(-L, L + 1):
            if x * x - x * y + y * y == n:
                out.append((x, y))
    return out


def ring_vec(v):
    """Exact Z[omega] vector proportional to the complex ray v (checked to 1e-9)."""
    v = np.asarray(v, dtype=complex)
    v = v / np.linalg.norm(v)
    i0 = int(np.argmax(np.abs(v) > 1e-9))
    for k in range(1, 400):
        n0 = k * abs(v[i0]) ** 2
        if abs(n0 - round(n0)) > 1e-7 or round(n0) == 0:
            continue
        for x, y in ring_elements(int(round(n0))):
            z = x + y * OMEGA
            u = v * (z / v[i0])
            cand = []
            ok = True
            for c in u:
                qq = 2 * c.imag / np.sqrt(3)
                p = c.real + qq / 2
                if abs(p - round(p)) > 1e-7 or abs(qq - round(qq)) > 1e-7:
                    ok = False
                    break
                cand.append((int(round(p)), int(round(qq))))
            if ok:
                return cand
    raise ValueError('not a ring vector: %s' % v)


def exact_seed_columns(O):
    return [ring_vec(O[:, j]) for j in range(3)]


def exact_config(cols, gen):
    """cols: 3 exact seed columns (int pairs).  Returns list of bases (lists of
    3 exact rays as Fraction pairs), in the order std, then copies k = 0..5 of
    the subgroup <gen> sorted as in common.subgroup, duplicates removed."""
    a, b = gen
    elems = sorted({((k * a) % 6, (k * b) % 6) for k in range(6)})
    std = [[ONE if i == k else ZERO for i in range(3)] for k in range(3)]
    bases = [std]
    for e1, e2 in elems:
        d = [ONE, q(*ZPOW[e1]), q(*ZPOW[e2])]
        B = [[mul(d[i], q(*c[i])) for i in range(3)] for c in cols]
        bases.append(B)
    out = []
    for B in bases:
        dup = any(all(any(same_ray(u, v) for v in C) for u in B) for C in out)
        if not dup:
            out.append(B)
    return out


def check_orthonormal_bases(bases):
    for B in bases:
        for i in range(3):
            assert not is_zero(hdot(B[i], B[i]))
            for j in range(i + 1, 3):
                assert is_zero(hdot(B[i], B[j]))
    return True


def match_float(bases, al, tol=1e-9):
    """Exact bases equal the float configuration (same order of settings and rays)."""
    assert len(bases) == len(al)
    for B, A in zip(bases, al):
        for u, v in zip(B, A):
            uc = np.array([to_c(t) for t in u])
            uc = uc / np.linalg.norm(uc)
            if abs(abs(np.vdot(uc, v)) - 1) > tol:
                return False
    return True
