"""Rational inequalities in WARP_AMPLITUDE.md. Standard library only."""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def curvature():
    h, R, N = Q(".63"), Q("1.3"), 48
    assert R**2 > Q(5, 3)
    assert R * h + Q(".4") * h**2 < 1
    for i in range(N):
        lo, hi = i * R / N, (i + 1) * R / N
        total = h * h
        for j in range(N):
            u, v = j * h / N, (j + 1) * h / N
            qp = 1 + lo * u - Q(".4") * v**2
            qm = 1 - hi * v - Q(".4") * v**2
            assert min(qp, qm) > 0
            p = (Q("1.04") * hi + Q(10, 3) * v * (1 + hi * v / 2)) / qp**3
            m = max(0, Q(10, 3) * v * (1 - lo * u / 2) - Q(".96") * lo) / qm**3
            total -= ((h - u) ** 3 - (h - v) ** 3) * (p + m) / 6
        assert total > Q(1, 3)
    assert 2 + 6 / (4 * Q(".9")) == Q(11, 3)
    print("PASS curvature average > 1/3 on 48 slope intervals")


def row(n, k, tau):
    b = Q(10, 3 * (n + 3) * (n + 4) - 8)
    t = Q(isqrt(b * 10**12 // 1) + 1, 10**6)
    assert t * t > b
    g = (1 - b) / 3 - b * b / k
    assert g > Q(".2") and (1 + b * b / (k * g)) < Q("1.04") and 3 * b / k < 1
    r = 2 - 6 * b / k
    if n == 0:
        gap = Q("4.78") - 10 * t * 13 / (7 * k)
        assert (8**2) * b > Q("4.78") ** 2
        potential = 28 * ((1 - b) / 3 + b * b / k) - 6
    else:
        gap = Q("3.46") - 10 * t / k
        assert Q("3.46") ** 2 < 12 and 10 * (13 - 7) < 2 * k * 7
        potential = Q(10, 3)
    assert gap > 0
    y = 1 / gap
    z2 = t * y + potential * y * y
    z = Q(isqrt(z2 * 10**12 // 1) + 1, 10**6)
    a = Q(isqrt(Q(10**12) / (2 * r) // 1) + 1, 10**6)
    assert z * z > z2 and 2 * r * a * a > 1
    f = t * 11 / (3 * g * k)
    c = 6 / (g * k)
    d = tau * (1 - f * b * a)
    u = tau * (f * a + c * (z * a + 3 * y)) / 2
    v = b * (f + c * z) / 2
    w = a + tau * f
    det = 2 * r * (d - u * u) - d * v * v - w * w - 2 * u * v * w
    assert d > u * u and det > Q(".01")
    print("PASS row", n, "denominator", k, "determinant > .01")


def levels():
    a = Q(10, 9) / (4 * Q(".9") ** 3)
    assert 6 / (Q(".225") * (1 - a)) < 44
    assert 4 + 44 / 8 < 10 and Q(11, 3) ** 2 < 100 * Q(".225")
    b = Q(".36")
    e = b / 10**6
    g = Q(".21")
    assert Q(3, 14) - e > g
    assert 2 + 16 / g + Q(11, 3) ** 2 * e / g**2 < 80
    assert 1 / (g - e) < 5 and 60 / (1 - 60 * e) < 61
    assert 6 / (1 - 6 * e) + 6 * 5 + 4 * 61 < 281
    assert (3 * 5**2 + 2 * 61**2 + 281**2) / (2 * (1 - 281 * e / 3)) < 50000
    assert 7 - 15 * b - 10 * b * b > 0
    assert Q("22.5") + 50000 * Q(1, 10**6) < 23
    print("PASS endpoint derivatives and angular comparison")


if __name__ == "__main__":
    curvature()
    for n, k, t in [
        (0, 17, 29),
        (1, 13, 23),
        (2, 10, 18),
        (3, 9, 18),
        (5, 8, 18),
        (8, 7, 16),
        (20, 6, 14),
    ]:
        row(n, k, Q(t, 100))
    levels()
