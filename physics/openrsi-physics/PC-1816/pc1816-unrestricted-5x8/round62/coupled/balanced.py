"""Rational comparisons for the common-state restrictions on a single block."""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 10**9


def root(x):
    assert x >= 0
    return Q(isqrt(x.numerator * N * N // x.denominator) + 1, N)


def verify():
    U = Q(141, 8000)
    R = Q(188, 1000)
    rho = Q(1635, 10000)
    lo, hi = Q(242, 1000), Q(258, 1000)
    assert R**2 > 2 * U and rho**2 > 3 * U / (2 - U)
    assert (3 + 3 * U / (2 - U)) * (3 - 3 * U / 2) == 9
    assert lo / (1 - lo) > rho
    c = hi / (1 - hi)
    assert (c + rho) / (1 + c * rho) < lo / (lo + hi)
    print("PASS at most one double per block in either direction")
    r = root(hi / lo)
    A = (hi * r - lo / r) / (lo + hi)
    B = (r + 1 / r) / 2
    g = root(hi / (1 - hi))
    C = root(2 * hi**2 / (1 - hi))
    n = 0
    # a = 3 <a0,G a0> - 1, t specifies the parallel fraction of h.
    for i in range(40):
        a = -R + 2 * R * i / 40
        b = a + 2 * R / 40
        h = root(3 * U / 2 - Q(3, 4) * max(0, a, -b) ** 2) / (1 + a)
        for j in range(40):
            t = Q(j, 40)
            p = (t + Q(1, 40)) * h
            q = root(1 - t * t) * h
            X = C + g * p
            upper = ((A * X + B * q) ** 2 * (1 - lo) / lo + (B * X + A * q) ** 2) / (
                2 * lo
            )
            assert upper < (1 - R) / (1 + b)
            n += 1
    print("PASS no split hits on the two remaining slots,", n, "boxes")


if __name__ == "__main__":
    verify()
