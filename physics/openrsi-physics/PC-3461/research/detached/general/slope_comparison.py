"""Exact rational arithmetic for slope_comparison.md. Run with assertions enabled."""

from fractions import Fraction as F
from math import comb

h = F(2, 5)
C = F(7, 6)
R = [52, 200, 1400]
W = [F(10, 3), F(5), F(7), F(28, 3), F(25)]
A = [F(11, 2) * a for a in W]


def moment(k, j, x=h):
    """Integral of t^k [t(1-t x)/(1-x)]^j / (1-x) for t in [0,1]."""
    return sum(comb(j, i) * (-x) ** i / (k + j + i + 1) for i in range(j + 1)) / (
        1 - x
    ) ** (j + 1)


def value(a, x=h):
    return sum(c * x**i for i, c in enumerate(a))


def integrate(a, shift, times):
    """Iterated primitive of x^shift times the polynomial with coefficients a."""
    for _ in range(times):
        shift += 1
        a = [F(c, i + shift) for i, c in enumerate(a)]
    return h**shift * value(a)


def run():
    if not __debug__:
        raise RuntimeError("Use assertions")
    # The omitted terms of 10 M_0 / x^4 after subtracting the cubic have
    # nonnegative Taylor coefficients. Thus the endpoint test suffices.
    for j in range(4):
        coeff = 10 * sum(
            F(comb(2, i) * (-1) ** i * comb(j - i + 2, 2), 3 + i)
            for i in range(min(j, 2) + 1)
        )
        assert coeff == W[j]
    assert 10 * moment(0, 2) < value(W)
    assert integrate(W, 0, 1) < 2
    assert h * h / 2 - integrate(W, 0, 3) > F(1, 30)

    # Coefficients bounding |Delta Y|/(C x^2).
    T = [(a + (R[i - 1] if 0 < i <= len(R) else 0)) / (i + 2) for i, a in enumerate(A)]
    E = [9 * a + 10 * b for a, b in zip(A, T)]
    Lh = sum(a * h**i * moment(i + 2, 2) for i, a in enumerate(E)) + 22 * h * value(
        A
    ) * moment(0, 3) * moment(3, 2)
    L0 = E[0] / 5
    L1 = E[0] * (F(3, 5) - F(2, 6)) + E[1] / 6 + 22 * A[0] / 24
    assert L0 < R[0] and L1 < R[1] and Lh < value(R)
    e = C * integrate(T, 2, 2) / h
    assert e < min(F(1, 5), C - 1)
    f = C * integrate(T, 2, 1)
    assert f < F(5, 6)

    # The common polynomial V is nondecreasing on this interval only
    # when its positive quadratic term dominates. Uniformly, V(t)/V(x)
    # is at most sigma for 0 <= t <= x <= h.
    sigma = F(4, 3) / (1 + 2 * h - 3 * h * h)
    assert sigma == F(100, 99)
    # Divide the upper Taylor bound for b by V(x). The g-coefficient
    # ratio is increasing by bounding 1+2x-3x^2 below by 1+4x/5.
    alpha = F(11, 4)
    B = (alpha * (1 + 2 * h + F(15, 4) * h * h) + 8 * h) / (1 + F(4, 5) * h)
    theta = integrate(A, 0, 3)
    assert theta < 1 and max(B, alpha) / (1 - theta) < 10
    d = (theta * sigma + 10 * C * integrate(R, 2, 3)) / (1 - theta)
    assert d < F(3, 4)
    square = (C * h * h / 5) ** 2 * (1 + 2 * h) / (1 - h) ** 3
    assert (F(1, 2) + F(11, 2) * h) ** 2 * square < F(3, 10) ** 2
    assert 4 * h * (1 - h / 3) ** 2 > F(13, 12) ** 2
    # Three slopes through x = 1/4.
    z = F(1, 4)
    assert value(A, z) < 30
    assert 22 * value(A, z) * moment(0, 3, z) < 270
    assert C * value(R, z) < 225
    assert C * value(T, z) < 37
    assert (3 * 2 * 225 + 10 * 37 + C * z * 270 + 9 * C * 30) / (1 - z) < 2900
    assert 30 * z**3 + 225 * C / 4 + 1800 * z / 5 < 200
    assert F(200, 30) < 7
    rhs = 10 * 200 + C * 2900 + 9 * C * 225 + z**3 * (F(3, 4) * 270 * z + 18 * 30)
    assert moment(4, 2, z) * rhs < 1800
    assert 1 + 2 * z + 15 * z * z / 2 < 2
    t = 30 * z**3 / 60
    b_error = (t + 2 * (225 * F(7, 4) * z**3 / 60 + 20 * 1800 * z**5 / 210)) / (1 - t)
    assert b_error < F(2, 3)
    assert F(1, 5) - 7 * 20 * z**5 > F(1, 16)
    print("Three-slope rational checks passed at x = 1/4.")
    print("All rational slope comparison inequalities passed at x = 2/5.")
    for label, number in (
        ("G/x error", e),
        ("G' error", f),
        ("adjoint error", d),
        ("Volterra norm", theta),
    ):
        print(f"  {label} bound {float(number):.8f}")


if __name__ == "__main__":
    run()
