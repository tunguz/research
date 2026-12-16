"""Exact inequalities for the flux-selected axis in reversal.md."""

from fractions import Fraction as Q
from math import factorial


def constants():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    m = Q(2, 3)
    # At M >= 2/3, 12M-4 < 32M-16. The gap increases with M.
    assert 12 * m - 4 < 32 * m - 16
    assert Q(0.667) > m
    # Negative potential after the stronger flux exclusion.
    assert Q(35, 2) * m - Q(5, 2) - Q(35, 16) * (32 * m - 16) < 0
    assert Q(35, 2) < Q(35, 16) * 32
    assert 2 * Q(3, 4) * Q(1, 4) == Q(3, 8)
    d0 = (Q(3, 4) - m) / Q(3, 8)
    assert d0 == Q(2, 9) and d0 * (1 + d0) > Q(1, 4)

    def radius2(d):
        return 1 / (d + d**2) + 4 + 9 * d / 4

    # For d >= 1/3 use convexity up to 2/3 and g < 1 afterwards.
    assert radius2(Q(1, 3)) == 7 and radius2(m) < 7
    assert 6 + 1 / (m + m**2) < 7
    assert Q(7, 4) < m + 2 * m**3 / (Q(16 + 7, 32) ** 2)
    edges = [d0, Q(29, 125), Q(1, 4), Q(7, 25), Q(1, 3)]
    margins = []
    for l, h, numerator in zip(edges, edges[1:], [2861, 2833, 2787, 2725]):
        r = Q(numerator, 1000)
        u = radius2(l)
        assert radius2(h) <= u < r**2
        a = Q(9, 32) - 1 / (8 * h)
        assert a < 0 < r + a
        margin = m + 2 * m**3 / ((16 + u) / 32) ** 2 - (r + a) ** 2 / 4
        assert margin > Q(9, 1000)
        margins.append(margin)
    assert len(margins) == 4
    print(
        "PASS selected-axis warp below 3/4, four finite checks and the unbounded tail"
    )

    # Shrinking strip. Positive series for ln 2 at atanh(1/3),
    # bounding the denominators of all terms beyond the first by 3.
    t = Q(1, 3)
    assert 2 * t == Q(2, 3) and 4 * (t + t**3 / (3 * (1 - t**2))) < Q(7, 5)
    assert 2 * 131072 == 512**2 and Q(4**3, 512) == Q(1, 8)
    assert Q(4**2, 512) == Q(1, 32) < Q(1, 2)
    y = Q(4, 15)
    assert y - (1 + Q(7, 8)) * y**2 == Q(2, 15)
    assert (3 * Q(7, 8) - 2, -1, 3 * Q(2, 15)) == (Q(25, 40), Q(-40, 40), Q(16, 40))
    assert 4 * t * (1 - t) ** 2 == Q(16, 27)
    for g, x in ((Q(9, 16), Q(16, 27)), (Q(3, 4), 1)):
        assert Q(5, 8) - Q(1, 6) / x > 3 * g / 5
    g, c = Q(9, 16), Q(4, 3)
    coeff = (c - 2 + 2 * g, c * (-1 + 3 * g) - 2 * g, g * (-2 * c + Q(2, 3)), g * c / 2)
    for y in (0, Q(1, 2)):
        assert 2 * coeff[2] + 6 * coeff[3] * y < 0
        assert sum(a * y**i for i, a in enumerate(coeff)) > 0
    print("PASS small-K selected-axis bound g^6 < 131072 K")

    jets()


def jets():
    xp = Q(1, 8)
    p0 = Q(1, 32)
    x = Q(".99")
    assert sum(Q(5**i, factorial(i)) for i in range(7)) > 1 / (1 - x)
    assert Q(5, 96) * 5 < Q(1, 2)
    assert 2 * (1 - p0) == Q(31, 16)
    for g in (0, p0):
        c = p0 - 31 * Q(g) / 16
        assert 1 - 2 * x + 6 * g * x + 3 * c * x**2 < Q("-.88")
        assert x - x**2 + 3 * g * x**2 + c * x**3 < Q(".074")
    assert Q(".88")**2 > 9 * Q(".074")
    assert Q(35, 2) - Q(5, 2) - Q(35, 16) * 9 < 0
    assert Q(2, 2**27) == (2 * p0**2 / 16) ** 2
    assert 1 - Q(10, 3) * xp - 5 * xp**2 > 0
    assert xp * (1 - xp) * (Q(3, 4) - 2 * Q(1, 16)) > (Q(1, 16) + xp) / 4
    assert Q(8, 7) ** 4 / p0**2 < 2**27
    assert 2 * (Q(343, 4096) * p0**2) ** 2 > Q(1, 2**27)

    g = Q(1, 8)
    p = Q(1, 16)
    d = Q(1, 12)
    assert g**4 > Q(2**17, 2**30)
    assert 2 * (1 - Q(1, 2048)) * (p - Q(1, 2048)) > p
    assert p**2 > Q(1, 2**31)
    x = Q(7, 5)
    assert g + p / (4 * (1 - g)) == Q(1, 7)
    b = g * (1 - g) + d / 2
    assert 2 * g * (1 - g) > b * x
    assert x + (3 * Q(1, 7) - 1) * x**2 - 2 * g * (1 - g) * x**3 + b * x**4 / 2 < 0
    j0 = 2 * 10**8
    assert 4 * d**2 * 2**30 / g > j0
    assert Q(1, 2**31) / d == Q(6, 2**30)
    assert 1 - Q(4, j0) > Q(".99")
    x = Q(1, 4)
    assert Q(".99") * (Q(1, 2) - 5 * x / 9 - 5 * x**2 / 12) > Q(3, 10)
    assert g + p * x / 2 + 48 * x**2 / 6 < Q(".64")
    assert 6 * Q(".64") < 6 * (1 - x)
    y = Q(1, 10000)
    loss = Q(".00065")
    assert (1 - 6 * y) * (j0 * y) / (1 + j0 * y) > 1 - loss
    assert loss < Q(".1") / 100
    assert 1 - 2 * Q(".64") == -Q(".28")
    for c, C, t in [(6, 9, Q(".01")), (Q(".1"), Q("3.2"), x)]:
        assert -c - 2 - Q(".28") + C * (1 - t) > 0
    b = Q("3.2")
    shift = Q(".058")
    assert (9 - b) / 100 == shift
    u = b * x + shift
    # Geometric bound on the exponential tail beginning with degree five.
    assert sum(u**i / factorial(i) for i in range(5)) + u**5 / (
        120 * (1 - u / 6)
    ) < Q(5, 2)
    assert 18 * Q(25, 4) < 113
    assert 113 + Q(25, 4) * Q(6, 2**30) < 114
    assert sum(Q(18**i, factorial(i)) for i in range(31)) > 1 + j0 // 4
    assert Q(25, 8) * x < 1
    excess = Q(".000011")
    assert Q(114 * 18, j0) + Q(3, 2**30) < excess
    assert 3 * x**2 / 10 == Q(3, 160) and x ** 3 / 10 == Q(1, 640)
    assert excess < 2 * d / 640 and loss < 6 * d / 640
    assert Q(2, 5) * 2 * x == Q(1, 5)
    assert 2 * (3 * d**2 / 800) ** 2 > Q(1, 2**30)
    print("PASS selected-axis square-root bounds for both signs")


if __name__ == "__main__":
    constants()
