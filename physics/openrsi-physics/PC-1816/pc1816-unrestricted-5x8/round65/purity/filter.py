"""Rational comparisons in the filtered-three-input lemma."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def check(cap):
    m, M = Q(303, 1000), Q(363, 1000)
    assert 2 * cap < (1 - 3 * m) ** 2 and 3 * m < 1
    assert 2 * cap < (3 * M - 1) ** 2 and 3 * M > 1

    # The projection case with one shared direction.
    assert m > Q(302, 1000) and m > M / 2
    assert 4 * m**2 > 3 * ((1 - m) / 2) ** 2
    # Common-vector rank patterns after removing the common direction.
    assert 4 * m**3 > 2 * Q(1, 27)
    assert 8 * m**3 > 4 * Q(1, 27)
    assert 12 * m**3 > 6 * Q(1, 27)
    assert (M - m) / 2 < Q(63, 1000)
    assert (1 - M) / 2 > Q(302, 1000) and (1 - m) / 2 < Q(349, 1000)

    # Affine lower bound in the sum of discarded physical weights.
    slope = Q(108, 1000)
    assert Q(2, 9) > 2 * slope
    z = (1 - M) / 2
    assert 2 * (-2 * z / 3 + 2 * z**2 + 2 * z**3) > slope
    assert M**3 / 2 + Q(9, 4 * 27) < slope
    assert M**3 / 2 + Q(4, 27) < 2 * slope
    print("PASS common-vector exclusion and discarded trace greater than two")


if __name__ == "__main__":
    check(Q(39, 10000))
