"""Rational checks for the inequalities in RADIAL_CURVATURE.md."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

V = Q(85, 8)
H = Q(63, 50)


def sum_roots_below(x, y, bound):
    """Prove sqrt(x) + sqrt(y) < bound without rounded roots."""
    assert x >= 0 and y >= 0 and bound > 0
    rest = bound**2 - x - y
    assert rest > 0 and rest**2 > 4 * x * y


def check_basic():
    assert H**10 > Q(39, 4)
    assert V == Q(35, 2) - Q(5, 2) - Q(35, 16) * 2
    assert V * H * Q(5, 4) < 17 and V * H * Q(11, 4) < 37
    assert Q(4, 3) ** 2 * Q(2, 3) * Q(1, 2) < 1
    assert (1 - Q(27, 200) ** 4) ** 3 > Q(999, 1000)
    print("PASS middle interval, negative curvature part, critical example")


def check_cut(j, allowance, c, e, bound):
    # a <= allowance*d^2/lambda^(3/2) and d <= 4 lambda.
    assert 8 * c * (5 + 32 * allowance) <= 3
    assert e == c - allowance > 0
    pi_lower = Q(157, 50)
    first = V * 16 * c * j**3 / pi_lower**2
    second = V * H * (Q(5, 4) * j**2 + Q(11, 4) / e)
    sum_roots_below(first, second, bound)


def check_orders():
    check_cut(2, 0, Q(3, 40), Q(3, 40), 27)
    check_cut(Q(5, 2), 0, Q(3, 40), Q(3, 40), 29)
    check_cut(4, Q(1, 40), Q(8, 125), Q(39, 1000), 44)
    for left, d, limit in [(5, Q(8, 5), 10), (6, Q(8, 3), 9), (7, Q(24, 7), 8)]:
        assert d == 8 - Q(32, left)
        sum_roots_below(V / 4, V * H * (Q(5, 4) + Q(11, 2) / d), limit)
        assert (limit - 1) * Q(left + 1, 2) < 29
    print("PASS order bounds 27, 29 and 44, including large d/lambda")


if __name__ == "__main__":
    check_basic()
    check_orders()
