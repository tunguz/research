"""Exact checks for the bounds in tilt_tail.md."""

from fractions import Fraction as F

import sympy as sp


def linearization():
    x, H, p, w = sp.symbols("x H p w", real=True)
    omega = sp.sqrt(15) / 4
    u = w + p / 3 - (x - 2 * H) / 12
    R = u + sp.Rational(1, 2)
    Z = (p**2 + p * H + H**2) / 3
    dx = (1 + x) * H
    dH = -x - R * H
    dp = R * p - Z
    dR = sp.Rational(1, 2) - (1 + x) / 4 - R**2 + R * p - Z / 2
    dw = dR - dp / 3 + (dx - 2 * dH) / 12
    target = -w - u**2 + 2 * u * p / 3 - Z / 6 + (x + 2 * u) * H / 12
    assert sp.expand(dw - target) == 0
    for i in (sp.I, -sp.I):
        z = x + i * (H + x / 4) / omega
        dz = dx + i * (dH + dx / 4) / omega
        target = (
            (-sp.Rational(1, 4) - i * omega) * z + x * H + i * (x / 4 - u) * H / omega
        )
        assert sp.expand(dz - target) == 0

    def flow(f):
        return H * f.diff(x) - (x + H / 2) * f.diff(H) - w * f.diff(w)

    P2 = (8 * x**2 - 4 * x * H + 10 * H**2) / 57
    C1 = w - (H + 5 * x / 2) / 12
    assert sp.expand(flow(P2) - P2 / 2 + H**2 / 3) == 0
    assert sp.expand(flow(C1) + u.subs(p, 0)) == 0
    print("PASS diagonalization and first two stable approximations")


def bounds():
    U = F("1.6")
    assert 1 + F(1, 3) + F(3, 12) < U
    assert U**2 + 2 * U / 3 + F(1, 6) + (1 + 2 * U) / 12 < F("4.2")
    assert (U + F(1, 4)) ** 2 < 4 * F(15, 16)
    b = F(1, 10000)
    M = F("1.01") * b
    A = 1 / (1 - 24 * M)
    assert b + 12 * M**2 < M and 24 * M < 1
    assert 12 * M / (1 - 12 * M) < 13 * b
    for c, limit in [(F("2.6"), F("5.3")), (F(12), F(25))]:
        assert 2 * c * M * A < limit * b
        assert 2 * c * A**3 < limit
    assert F("2.6") * M**2 < F("2.7") * b**2
    assert 4 * U * M < F("6.5") * b
    assert 4 * U * A < F("6.5") and 4 * U * 24 * A**3 < 156
    assert F("2.6") * (M + b) * 12 * M**2 < 65 * b**3
    assert 4 * U * 12 * M**2 < 79 * b**2
    print("PASS all graph, rotation and scale constants")


if __name__ == "__main__":
    linearization()
    bounds()
