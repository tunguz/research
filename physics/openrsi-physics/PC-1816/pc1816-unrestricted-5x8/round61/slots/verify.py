"""Verify the two-variable inequalities in the no-path proof, using only integers and fractions."""

from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertion checks")
U = F(141, 8000)
A = F(3, 250)
B = F(1, 250)
G0, G1 = F(27, 100), F(2, 5)
S = 10**10


def upper_sqrt(z):
    assert isinstance(z, F) and z >= 0
    return F(1 + isqrt(z.numerator * S * S // z.denominator), S)


def near_zero(l, h):
    return max(F(0), l, -h)


def lower_f(z, k):
    assert 0 <= k < z <= 1
    return z + k - 2 * z * k - 2 * upper_sqrt(k * (1 - k) * z * (1 - z))


def test(g0, g1, x0, x1):
    # x is the largest free overlap with the pin, so x >= g.
    if x1 < g0:
        return True
    x0 = max(x0, g0)
    a, b = 3 * g0 - 1, 3 * g1 - 1
    c, d = 3 * x0 - 1, 3 * x1 - 1
    # Minima of (3g-1)^2 and (3x-1)^2 on the rectangle.
    e, m = near_zero(a, b) ** 2, near_zero(c, d) ** 2
    if e > 2 * U:
        return True
    # The threshold K(g) is at most k on this entire rectangle.
    T = (A - e / 3) / (1 + g0) ** 2
    assert 0 < T < F(1, 100)
    k = max(B, T / (1 - 4 * T))
    assert k < F(1, 100)
    # Preserve the joint constraint on h, g, and x.
    dot = min(a * c, a * d, b * c, b * d)
    h = max(G0, (2 + dot - upper_sqrt((2 * U - e) * (4 - m))) / 6)
    # Clipping the lower bound on f(g) to 1/4 makes the final bound
    # increasing (weakly) in both f(x) and f(g).
    t = min(F(1, 4), lower_f(g0, k))
    M = lower_f(x0, k)
    return M + max(1, 3 - 4 * M) * t + h > 1


def verify():
    assert 0 < G0 < G1 <= 1 and (3 * G0 - 1) ** 2 > 2 * U and (3 * G1 - 1) ** 2 > 2 * U
    assert 3 * G0 < 1 < 3 * G1
    assert 2 * U / 3 < A and ((1 - B) / (1 + B)) ** 2 == F(62001, 63001)
    todo = [(G0, G1, G0, F(1), 0)]
    leaves = depth = 0
    while todo:
        g, G, x, X, n = todo.pop()
        if test(g, G, x, X):
            leaves += 1
            depth = max(depth, n)
            continue
        assert n < 50, (g, G, x, X)
        if 4 * (G - g) >= X - x:
            t = (g + G) / 2
            todo.extend(((g, t, x, X, n + 1), (t, G, x, X, n + 1)))
        else:
            t = (x + X) / 2
            todo.extend(((g, G, x, t, n + 1), (g, G, t, X, n + 1)))
    print("PASS midpoint inequalities,", leaves, "boxes, maximum depth", depth)


if __name__ == "__main__":
    verify()
