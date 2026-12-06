"""Exact arithmetic in Z[w] (w = exp(2 pi i / 3)) and ray utilities.

Element a + b w  <->  (a, b).  Vectors are tuples of three elements.
"""
import itertools

Z0, Z1 = (0, 0), (1, 0)
W, W2 = (0, 1), (-1, -1)
UNITS = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]   # 1,-w^2,w,-1,w^2,-w


def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def neg(x): return (-x[0], -x[1])
def mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def conj(x): return (x[0] - x[1], -x[1])
def norm(x): return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def inner(x, y):
    s0 = s1 = 0
    for a, b in zip(x, y):
        c = conj(a)
        p = mul(c, b)
        s0 += p[0]; s1 += p[1]
    return (s0, s1)


def cross(x, y):
    return (sub(mul(x[1], y[2]), mul(x[2], y[1])),
            sub(mul(x[2], y[0]), mul(x[0], y[2])),
            sub(mul(x[0], y[1]), mul(x[1], y[0])))


def perp(x, y): return tuple(conj(c) for c in cross(x, y))
def parallel(x, y): return all(c == Z0 for c in cross(x, y))
def orth(x, y): return inner(x, y) == Z0
def is_zero(v): return all(c == Z0 for c in v)


def gcd_reduce(v):
    """Divide by the integer content (not the full Z[w] gcd) to keep sizes small."""
    from math import gcd
    g = 0
    for a, b in v:
        g = gcd(g, gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    return v


def canon(v):
    """Canonical representative of the ray: integer-content reduced, then the
    unit multiple whose first nonzero entry is lexicographically largest."""
    v = gcd_reduce(v)
    best = None
    for u in UNITS:
        w = tuple(mul(u, c) for c in v)
        k = next(i for i in range(3) if w[i] != Z0)
        key = (w[k], w)
        if best is None or key > best[0]:
            best = (key, w)
    return best[1]


def to_complex(v):
    w = complex(-0.5, 3 ** 0.5 / 2)
    return [a + b * w for a, b in v]
