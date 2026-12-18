"""Exact checks for the angular cap barrier. See orient_energy.md."""

from fractions import Fraction as Q

import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions.")


def checks():
    x, z, h = sp.symbols("X z h")
    G, a, w, L, J, A, U, V, b = sp.symbols("G a w L J A U V b")
    # Energy and the AM-GM constant, K = G^3 L^2 J.
    energy = -b * (a + w) - a**2 + a * w - w**2
    assert (
        sp.expand(
            energy - (b**2 / 4 - 3 * b * a / 2 - 3 * a**2 / 4 - (w + (b - a) / 2) ** 2)
        )
        == 0
    )
    assert sp.expand((18**3) * G**3 * (L / 2) ** 2 * J - 1458 * G**3 * L**2 * J) == 0

    B = 2 + b**2 / 2 - 6 * G
    X = 2 - b**2 / 4
    f = 2 * (x - z) / 3
    t = z * (6 - 2 * z)
    assert sp.expand(3 * (B - f.subs(x, X)) - 2 * (1 + b**2 + z - 9 * G)) == 0
    assert sp.expand(4 * b**2 + 7 * z - 5 - (27 + 7 * z - 16 * X)) == 0
    # Derivative of B-f(X) at B=f(X).
    c = f * (1 + f.diff(x) / 2)
    boundary = b * f - 6 * A - f.diff(x) * (-b * f / 2)
    assert sp.expand(boundary - (b * c - 6 * A)) == 0
    d = 6 - 2 * x - f
    assert d.subs({x: Q(7, 4), z: 0}) == Q(4, 3)
    test = 3 * (2 - x) * c * (2 * d + c) - (x + f) * d**2 + t * d
    assert sp.expand(test - 4 * (x - z) * (z + 1) * (27 + 7 * z - 16 * x) / 27) == 0
    # For X<=z, the boundary B=0 has c=0.
    assert sp.expand(t - x * (6 - 2 * x) - 2 * (z - x) * (3 - z - x)) == 0

    # h=bV/U, valid on any segment with U nonzero.
    rate = 3 * h - 10 + h * (2 - (6 + h) * G) / b**2
    raw = B * V / U + b * ((3 * b * V / 2 - 10 * U) / U - V * (G * V - b * U) / U**2)
    assert sp.cancel(raw.subs(V, h * U / b) / b - rate) == 0
    assert sp.cancel(rate.subs(h, 2) - (-4 + (4 - 16 * G) / b**2)) == 0
    assert (
        sp.cancel(rate.subs(h, 6) - ((4 - 8 * z) + 8 * (1 + b**2 + z - 9 * G)) / b**2)
        == 0
    )
    print("PASS energy square, moving boundary factorization and both ratio barriers")

    # The second entry test starts even before the turn of Q.
    gap = 4 * (b**2 + 4 - 6 * G) - 3 * (a + b) ** 2
    assert sp.expand(gap - 4 * (energy + (w + (b - a) / 2) ** 2 - 6 * G + 4)) == 0
    t = b - 1
    d = 1 + b
    P = 5 * d**2 / 96
    bder = B.subs(G, P)
    assert sp.expand(16 * bder - (3 * b**2 - 10 * b + 27)) == 0
    assert 10**2 < 4 * 3 * (27 - 16)
    assert sp.expand(8 * (2 * bder + d * b) - (11 * b**2 - 2 * b + 27)) == 0
    assert 2**2 < 4 * 11 * 27
    diff = 3 * (2 * bder / d + b) ** 2 - 4 * (b**2 + 4 - 6 * P)
    squares = t**2 * (187 * t**2 + 424 * t + 600) + 544 * t**2 - 288 * t + 48
    assert sp.cancel(64 * d**2 * diff - squares) == 0
    assert 424**2 < 4 * 187 * 600 and 288**2 < 4 * 544 * 48
    y = sp.Symbol("y")
    y_s = B * V / U + d * ((3 * b * V / 2 - 10 * U) / U - V * (G * V - b * U) / U**2)
    rate = B * y + 5 * b * d * y / 2 - 10 * d**2 - G * y**2
    assert sp.cancel(d * y_s.subs(V, y * U / d) - rate) == 0
    assert rate.subs(y, 0) == -10 * d**2
    upper = 12 * bder + 30 * b * d - 10 * d**2 - 144 * P
    assert sp.expand(rate.subs(y, 12) - upper - 216 * (P - G)) == 0
    assert sp.expand(upper - (30 - 42 * d + 59 * d**2 / 4)) == 0
    assert 42**2 - 59 * 30 == -6
    print("PASS low-warp entry before the turn and both ratio tests")

    for n, q in [
        (128, Q(7, 16)),
        (256, Q(1, 3)),
        (512, Q(1, 4)),
        (1024, Q(3, 16)),
        (2048, Q(1, 7)),
    ]:
        assert Q(1, 7) <= q <= Q(1, 2)
        assert (q * (6 - 2 * q)) ** 3 < Q(1458, n)
        print(f"PASS K >= 1/{n} with parameter {q} and b >= 1")
    assert (1 + 4 + Q(1, 3)) / 9 == Q(16, 27) > Q(9, 16)
    assert (4 - Q(5, 8)) / 6 == Q(9, 16)
    assert 4 * Q(9, 8) ** 2 > 5
    print("PASS zero parameter for all K > 0 at b >= 9/8")


if __name__ == "__main__":
    checks()
