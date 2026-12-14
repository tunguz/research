"""Exact checks supporting CC_ORDER_TWO.md. Run with SymPy and assertions."""

from fractions import Fraction as F

from sympy import Rational, diff, simplify, sqrt, symbols

if not __debug__:
    raise RuntimeError("Assertions are required")


def identities():
    q, L = symbols("q L", positive=True)
    R, p, H = symbols("R p H", real=True)
    G6 = 4 - L + 4 * R * p - 2 * (p**2 + p * H + H**2) / 3
    rhs = {
        q: R * q,
        R: G6 / 4 - Rational(1, 2) - R**2,
        p: R * p - (p**2 + p * H + H**2) / 3,
        L: L * H,
        H: 1 - L - R * H,
    }

    def dt(expr):
        return sum(diff(expr, v) * val for v, val in rhs.items())

    X = 2 * R - p - H / 2
    assert simplify(dt(X) - (Rational(1, 2) - R * X)) == 0
    x = X * sqrt(2) * q
    d = H * q / sqrt(2)
    Qx = 2 * sqrt(2) * R * q
    z = q**2 * (L - 1) + Qx * d + d**2
    assert simplify(dt(x) - q / sqrt(2)) == 0
    assert simplify(dt(d) - (1 - L) * q / sqrt(2)) == 0
    assert simplify(z / q**2 - (L - 1 + 2 * R * H + H**2 / 2)) == 0
    assert simplify((Qx - x) / (sqrt(2) * q) - p - H / 2) == 0
    oscillator = sqrt(q) * H
    omega2 = L + (G6 / 2 - 1) / 4 - 3 * R**2 / 4
    assert simplify(dt(dt(oscillator)) + omega2 * oscillator) == 0


def phase_box():
    # Bounds on |R|, |p|, |L-1| and |H| throughout a quarter-step.
    R, p, a, H = F(5, 8), F(3, 32), F(1, 8), F(1, 8)
    z = (p**2 + p * H + H**2) / 3
    upper = F(1, 4) + p**2 / 4 + a / 4
    lower = F(1, 4) - R**2 - R * p - a / 4 - z / 2
    assert F(11, 20) + max(upper, -lower) / 4 < R
    assert F(1, 16) + (R * p + z) / 4 < p
    assert F(1, 16) + (1 + a) * H / 4 < a
    assert F(1, 16) + (a + R * H) / 4 < H
    g6 = 3 - a - 4 * R * p - 2 * z
    omega2 = 1 - a + (g6 / 2 - 1) / 4 - 3 * R**2 / 4
    assert omega2 > F(16, 25)
    assert F(49, 4) * F(4, 5) > 3 * F(22, 7)


if __name__ == "__main__":
    identities()
    phase_box()
    print("PASS angular sign variables, oscillator equation and strict Sturm bounds.")
