"""Exact Q(omega) helpers for the Z6 stress check (independent of round2/phasecopy).

Elements of Q(omega) are pairs (a, b) of Fractions meaning a + b*omega,
omega = exp(2 pi i / 3), omega^2 = -1 - omega.
Rays are stored canonically: first nonzero coordinate scaled to 1.
"""
from fractions import Fraction as Fr
import itertools
import math

import numpy as np

ZERO = (Fr(0), Fr(0))
ONE = (Fr(1), Fr(0))
OMEGA = (Fr(0), Fr(1))
ZETA = (Fr(1), Fr(1))          # 1 + omega = exp(i pi / 3)
SQ3 = math.sqrt(3.0)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def conj(x):
    a, b = x
    return (a - b, -b)


def norm(x):
    a, b = x
    return a * a - a * b + b * b


def inv(x):
    n = norm(x)
    c = conj(x)
    return (c[0] / n, c[1] / n)


def div(x, y):
    return mul(x, inv(y))


def is0(x):
    return x[0] == 0 and x[1] == 0


def to_c(x):
    return complex(float(x[0]) - 0.5 * float(x[1]), float(x[1]) * SQ3 / 2)


def from_c(z, maxden=100000, tol=1e-9):
    b = 2 * z.imag / SQ3
    a = z.real + b / 2
    fa = Fr(a).limit_denominator(maxden)
    fb = Fr(b).limit_denominator(maxden)
    x = (fa, fb)
    if abs(to_c(x) - z) > tol:
        raise ValueError('not in Q(omega) at tol: %r' % (z,))
    return x


def zpow(e):
    r = ONE
    for _ in range(e % 6):
        r = mul(r, ZETA)
    return r


def canon_ray(v):
    """v: tuple of 3 Q(omega) elements, not all zero -> canonical tuple."""
    k = next(i for i in range(3) if not is0(v[i]))
    s = inv(v[k])
    return tuple(mul(s, c) for c in v)


def ray_from_complex(v, tol=1e-9):
    v = np.asarray(v, dtype=complex)
    k = int(np.argmax(np.abs(v) > 1e-7))
    out = []
    for i in range(3):
        if abs(v[i]) < 1e-9:
            out.append(ZERO)
        else:
            out.append(from_c(v[i] / v[k]))
    r = canon_ray(tuple(out))
    # check: same ray as v
    rc = np.array([to_c(c) for c in r])
    ov = abs(np.vdot(rc, v)) / (np.linalg.norm(rc) * np.linalg.norm(v))
    if abs(ov - 1) > tol:
        raise ValueError('ray reconstruction failed')
    return r


def inner(u, v):
    s = ZERO
    for a, b in zip(u, v):
        s = add(s, mul(conj(a), b))
    return s


def nrm2(u):
    return sum((norm(c) for c in u), Fr(0))


def N(u, v):
    return norm(inner(u, v)) / (nrm2(u) * nrm2(v))


def bargmann(u, v, w):
    x = mul(mul(inner(u, v), inner(v, w)), inner(w, u))
    d = nrm2(u) * nrm2(v) * nrm2(w)
    return (x[0] / d, x[1] / d)


def apply_diag(d, v):
    return tuple(mul(a, b) for a, b in zip(d, v))


def to_np(r):
    v = np.array([to_c(c) for c in r])
    return v / np.linalg.norm(v)
