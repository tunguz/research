"""Rational bounds for the order-one attachment test. See ONE_ATTACHMENT.md."""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions.")


def upper(x, square_root=False):
    scale = 10**9
    x *= scale**2 if square_root else scale
    i = x.numerator // x.denominator
    return Q((isqrt(i) if square_root else i) + 1, scale)


def mean_test():
    q, m, n = Q(21, 26), Q(7, 26), Q(".085")
    assert 8 * q + 28 * m == 14
    assert q * q * n * n < 3 * Q(".04") ** 2
    assert 28 * m * n < Q(".642") and q < Q(".808")
    assert Q("2.83") ** 2 > 8 and Q("2.59") ** 2 > Q(20, 3)
    # Error for the negative mean case divided by D/8. Each ratio decreases.
    cost = 8 * Q(".04") + 3 * Q(".08") * Q("2.83") + Q(".642") * Q("2.59")
    assert 1 - Q(".7") * q - Q(".04") > Q(".39")
    assert cost + Q(9, 4) * Q(".08") ** 2 / Q(".39") < 14 * Q(".2")
    # Pointwise and integrated bounds for the space spanned by 1 and x.
    y = Q(7, 27)
    assert Q(35, 16) * (1 - y) ** 2 * (1 + 9 * y) < Q("4.01")
    assert Q(315, 16) * (Q(1, 3) - Q(2, 5) + Q(1, 7)) == Q(3, 2)
    assert Q(35, 16) * Q(8, 15) < Q(3, 2)
    assert Q("4.01") * Q(3, 2) < Q("2.46") ** 2
    assert cost + 9 * (q * Q("2.83") * n + Q(".04")) * Q("2.46") < 14 * Q(".7")
    print("PASS order-one mean from centered norm with no angular cutoff")


def capture(n, radius):
    h = Q(".2")
    c = Q(1)
    assert Q("3.05") * n + Q("2.21") * h < 1
    v = Q("1.3") * n / (1 - Q("3.05") * n - Q("2.21") * h)
    for step in range(12):
        h = min(h, upper(Q(".54") * n + Q("1.4") * n * v))
        u = Q(".41") * upper((h**2 + n**2) * (1 + v**2), True)
        assert u < 1
        r = upper(n / (1 - u))
        if step == 0:
            assert n + r < 1
        c = min(
            c,
            upper(
                r
                * (
                    min(Q("1.3") * n, Q(".56") * r + Q("1.3") * c)
                    + Q(".193") * h
                    + (min(4 * n, Q("1.8") * r + 4 * c) + Q("2.3") * h) * v
                )
            ),
        )
        h = min(h, upper(Q(".1308") * r + Q(".54") * c + Q("1.4") * n * v))
        v = min(
            v,
            upper(
                Q(".754") * r
                + Q("1.3") * c
                + (min(Q("3.05") * n, Q("1.8") * r + Q("3.05") * c) + Q("2.21") * h) * v
            ),
        )
    assert h < Q(".063") and v < Q(".195") and c < Q(".022")
    assert r < radius
    print("PASS centered norm", n, "radius", r, "mean", h, "mode", v, "warp", c)


if __name__ == "__main__":
    b, m = Q(5, 26), Q(7, 26)
    assert Q(".41") ** 2 > b**2 * Q(9, 2)
    mean_test()
    capture(Q(".085"), Q(".089"))
    capture(Q(".072"), Q(".075"))
    assert b**2 * (1 + 1000001 * (Q(".089") / Q(".11")) ** 51) < 1
    assert Q(".0088") < 2 * b * m * Q(".085")
    assert Q(".00745") < 2 * b * m * Q(".072")
    print("PASS positive path, oscillation thresholds and upper disk")
