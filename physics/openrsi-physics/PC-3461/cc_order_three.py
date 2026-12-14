"""Rational checks of the strengthened Sturm estimate for order three."""

from fractions import Fraction as F

from cc_order_two import identities


def phase_box():
    R, p, a, H = F(31, 50), F(3, 32), F(1, 64), F(1, 64)
    z = (p**2 + p * H + H**2) / 3
    upper = F(1, 4) + p**2 / 4 + a / 4
    lower = F(1, 4) - R**2 - R * p - a / 4 - z / 2
    assert F(27, 50) + max(upper, -lower) / 4 < R
    assert F(1, 16) + (R * p + z) / 4 < p
    assert F(1, 128) + (1 + a) * H / 4 < a
    assert F(1, 128) + (a + R * H) / 4 < H
    g6 = 3 - a - 4 * R * p - 2 * z
    omega2 = 1 - a + (g6 / 2 - 1) / 4 - 3 * R**2 / 4
    assert omega2 > F(22, 25) ** 2
    assert F(58, 4) * F(22, 25) > 4 * F(22, 7)


if __name__ == "__main__":
    identities()
    phase_box()
    print("PASS angular variables, oscillator equation and order-three Sturm bounds.")
