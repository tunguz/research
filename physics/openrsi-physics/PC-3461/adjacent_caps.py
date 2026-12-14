"""Exact separation and overlap of consecutive certified intervals."""

from fractions import Fraction as Q
from sympy import symbols, fraction, Poly, cancel
from angular_orders import cap_width, seed, in_cap

if not __debug__:
    raise RuntimeError("Enable assertions.")

x = symbols("x")
FIRST = 1499998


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
    for n in range(7):
        assert 1 - seed(n) / seed(n + 1) > cap_width(n + 1) + Q(225, (n + 3) ** 9)
    gap = 1 - angular(x) / angular(x + 1)
    width = scale(x + 1) ** 2 / 100000
    sep = positive(gap - width - 225 / x**9, 10, FIRST + 2)
    overlap = positive(width - (angular(x + 1) / angular(x) - 1), FIRST + 3)
    print("PASS strict separation through order", FIRST - 1, "degrees", sep)
    print("PASS strict overlap starting at order", FIRST, "degrees", overlap)
    assert not in_cap(seed(FIRST - 1), FIRST)
    assert in_cap(seed(FIRST), FIRST + 1)
    print("PASS calculator on both sides of the transition")
