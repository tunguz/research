"""Rational upper sums for the wing-length comparison in PERSISTENT_WINGS.md."""

from fractions import Fraction as F
from math import isqrt

SCALE = 10**10
D = F(63, 50)


def upper(x):
    """Round a nonnegative rational upwards on a fixed grid."""
    assert x >= 0
    return F((x.numerator * SCALE + x.denominator - 1) // x.denominator, SCALE)


def exp_upper(x):
    """For 0 <= x < 1, truncate and majorize the remaining series."""
    assert 0 <= x < 1
    term = F(1)
    total = term
    for j in range(1, 10):
        term *= x / j
        total += term
    return upper(total + term * x / (10 - x))


def kernel_bound(n=160):
    """Enclose the weighted Volterra gain for exp(Theta) <= D."""

    def v(z):
        return z / (4 - 3 * z)

    step = (D - 1) / n
    total = F(0)
    for i in range(n):
        z = 1 + i * step
        r = z + step
        a = (r * r - 1) / 2
        b = D / z - 1
        inner = F(0)
        for j in range(n):
            f = F(j, n)
            w0 = z + f * (D - z)
            w1 = r + F(j + 1, n) * (D - r)
            inner += upper((1 - f) * (v(w1) / v(z)) ** 3 / w0)
        bracket = 1 + (3 + 9 * v(r)) * (D - z) * inner / n
        total += upper(step * 3 * (3 * v(r) - 1) * a * b * bracket / (a + b) / z)
    assert total < F(13, 20)
    assert exp_upper(F(13, 20)) < F(48, 25)
    return total


def slope_bound(n=512):
    """Bound exp(Theta) if r <= -sqrt(8), using successive upper envelopes."""
    # The quadratic comparison gives T^2 <= 1/2.
    # The first envelope is G <= min(1, 2/(3(1-y))).
    g = [min(1, F(2 * n, 3 * (n - j))) for j in range(1, n)] + [F(1)]
    lower_sqrt8 = F(isqrt(8 * SCALE**2), SCALE)
    rates = []
    for _ in range(8):
        # B(y) = int_0^y t f(t) dt + y/(1-y) int_y^1 (1-t) f(t) dt
        f = [6 * val - 2 for val in g]
        assert min(f) >= 0
        right = [F(2 * n - 2 * j - 1, 2 * n * n) * f[j] for j in range(n)]
        c = sum(right)
        assert 0 < c < 2
        root = F(isqrt(int((8 - 4 * c) * SCALE**2)), SCALE)
        t2 = upper((2 / (lower_sqrt8 + root)) ** 2)
        b_left, b_right, tau = F(0), c, F(0)
        times = []
        for j in range(n):
            b_left += F(2 * j + 1, 2 * n * n) * f[j]
            b_right -= right[j]
            b = b_left
            if j < n - 1:
                b += F(j + 1, n - j - 1) * b_right
            assert t2 * b < 1
            tau += upper(t2 / (n * (1 - t2 * b)))
            times.append(tau)
        d = exp_upper(tau)
        rates.append(float(d))
        if d < D:
            return rates
        lower = max(0, 4 * d - 3 * d * d)
        assert 2 * tau < 1
        factor = 2 - F(4, 3) * lower
        g = [min(1, upper(F(2, 3) * exp_upper(factor * x))) for x in times]
    raise AssertionError("slope exclusion did not close")


if __name__ == "__main__":
    assert (1 - 2 * F(43, 100) ** 2) * D**2 >= 1
    print("Volterra gain <=", float(kernel_bound()))
    print("exp(Theta) upper bounds for r <= -sqrt(8)", slope_bound())
