"""Exact separation and overlap of consecutive angular counting intervals."""

from fractions import Fraction as Q
from sympy import symbols, fraction, Poly, cancel
from angular_orders import (
    ONE_ANGULAR_CUTOFF, TWO_ANGULAR_CUTOFF, THREE_ANGULAR_CUTOFF,
    cap_width, seed, in_cap, last_covered,
)

if not __debug__:
    raise RuntimeError("Enable assertions.")

x = symbols("x")
FIRST_PERSISTENT = 1499998


def scale(l):
    return 10 / (3 * l * (l + 1) - 8)


def angular(l):
    m = (1 - scale(l)) / 3
    return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


def positive(expr, left, right=None):
    # Homogenize the shifted polynomial under x = left + (right-left)*t/(1+t).
    degrees = []
    for part in fraction(cancel(expr)):
        poly = Poly(part, x, domain="QQ").shift(left)
        if right is not None:
            d = poly.degree()
            assert right > left and poly.eval(right - left) > 0
            poly = Poly(
                sum(
                    c * (right - left) ** i * x**i * (1 + x) ** (d - i)
                    for (i,), c in poly.terms()
                ),
                x,
                domain="QQ",
            )
            assert poly.degree() == d
        assert min(poly.all_coeffs()) > 0
        degrees.append(poly.degree())
    return tuple(degrees)


if __name__ == "__main__":
    assert 0 == seed(0) * (1 - cap_width(0))
    assert 0 == ONE_ANGULAR_CUTOFF == seed(1) * (1 - cap_width(1)) < seed(0) < seed(1)
    for n in (0, 1, 2, 3):
        assert not in_cap(Q(0), n)
        assert in_cap(Q(1, 10**200), n)
    print("PASS angular overlap at orders 0 and 1 on", f"(0, {seed(0)})")
    assert 0 == TWO_ANGULAR_CUTOFF == seed(2) * (1 - cap_width(2))
    print("PASS angular overlap at orders 1 and 2 on", f"(0, {seed(1)})")
    print("PASS angular overlap at orders 0, 1 and 2 on", f"(0, {seed(0)})")
    assert 0 == THREE_ANGULAR_CUTOFF == seed(3) * (1 - cap_width(3))
    assert last_covered(Q(1, 10**200)) == 3
    print("PASS angular overlap at orders 2 and 3 on", f"(0, {seed(2)})")
    print("PASS angular overlap at orders 0 through 3 on", f"(0, {seed(0)})")
    for n in range(3, 7):
        assert 1 - seed(n) / seed(n + 1) > cap_width(n + 1) + Q(225, (n + 3) ** 9)
    gap = 1 - angular(x) / angular(x + 1)
    width = scale(x + 1) ** 2 / 100000
    sep = positive(gap - width - 225 / x**9, 10, FIRST_PERSISTENT + 2)
    overlap = positive(width - (angular(x + 1) / angular(x) - 1), FIRST_PERSISTENT + 3)
    print("PASS strict separation for 3 <= n <=", FIRST_PERSISTENT - 1, "degrees", sep)
    print("PASS strict overlap for n >=", FIRST_PERSISTENT, "degrees", overlap)
    assert not in_cap(seed(FIRST_PERSISTENT - 1), FIRST_PERSISTENT)
    assert in_cap(seed(FIRST_PERSISTENT), FIRST_PERSISTENT + 1)
    print("PASS calculator on both sides of the high-order transition")
