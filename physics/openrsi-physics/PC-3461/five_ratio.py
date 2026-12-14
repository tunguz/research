"""Slope extrema on the attached order-five disk, using phase-gradient jets."""

from fractions import Fraction as Q
from five_path import R, b, rho, g
from odd_extend_jets import pencil, upper_sqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def main():
    d = 24
    rows = pencil(8, d, ratio=True)
    assert rows[0] == [0, -2 * (1 - b) / 3]
    assert all(c == 0 for row in rows for c in row[::2])
    x, y = upper_sqrt(3), upper_sqrt(17)
    bound = Q(22, 7) * g * R
    hess = Q(0)
    for k, row in enumerate(rows, start=1):
        mag = sum(abs(c) * x**i * y ** (k - i) for i, c in enumerate(row))
        bound += mag * R**k
        if k >= 2:
            hess += mag * k * (k - 1) * rho ** (k - 2)
    assert R == Q(".020") and rho == Q(".012")
    delta = Q(".001")
    remainder = 2 * bound * ((rho + delta) / R) ** (d + 1) / delta**2
    print("Order 5 slope bounds in millionths, rounded up")
    print([1 + v * 10**6 // 1 for v in (bound, hess, remainder)])
    assert bound < Q(".1") and hess < 2 and remainder < 5
    assert 2 * (1 - b) / x - 7 * rho > 1
    assert (Q(".158") + 35 * rho) * 7 < 8
    print("PASS order 5 slope count on the attached disk, degree 24")


if __name__ == "__main__":
    main()
