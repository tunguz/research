"""Increasing K in the varying-width incoming cone. See scale_reduce.md."""

from fractions import Fraction as Q


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    d, M, E, g = map(Q, (".15", "4.25", "2.5", "2.60"))
    r = Q("2.062")
    assert r**2 > M
    z = d**2
    K = Q("2.90") - Q(".35") * M
    C = Q("6.25") - Q(".45") * M
    A = Q("9.90") - Q("4.30") * r
    assert K > 0 and C > 0 and A > 0
    W = 1 - Q("1.2") * z * E - Q(".75") * Q(".71") * z**2 * E**2
    Y = M * (1 + g * z)
    assert W > Q(".93")
    assert A * W - Q(".71") * Y * z > Q(".88")
    assert C * W - 2 * r * d * (Q(".4") + Q(".71") * z * E / 4) > Q("3.77")


if __name__ == "__main__":
    margins()
    print("PASS increasing angular constant in the varying-width incoming cone")
