"""Algebra and rational certificates for MODE_INDEX.md, using SymPy."""

from fractions import Fraction as F
from math import isqrt
import sys

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def verify_identities():
    Q, R, G, L, J, a, h = variables = sp.symbols("Q R G L J F H", positive=True)
    derivs = (
        R,
        6 * G - 2,
        G * a / Q,
        L * (h - 2 * a) / Q,
        J * (a - 2 * h) / Q,
        2 * G - 2 + L,
        4 * G - 2 + J,
    )

    def dx(expr):
        return sp.factor(sum(expr.diff(v) * d for v, d in zip(variables, derivs)))

    def check(expr):
        assert sp.cancel(expr) == 0, expr

    P = G * L
    K = G * P**2 * J
    check(dx(K))
    M = sp.Matrix(
        [
            [sp.Rational(1, 2), 1, 0, 0],
            [1, sp.Rational(4, 3), 1, 0],
            [0, 1, -2, 1],
            [0, 0, 1, -2],
        ]
    )
    assert M * sp.Matrix([-6, 3, 2, 1]) == sp.zeros(4, 1)
    C = sp.Matrix([-4 * Q, 6 * Q * G, Q * L, Q * J])
    for u, source in zip(C, M * C):
        check(Q * dx(Q * dx(u) / u) - source)
    check(dx(R * (a + h) - a * a + a * h - h * h - Q * (6 * G + L + J - 4)))

    f, q, D = 6 * G / L, J / L, Q * L
    A, B, u = 6 * Q**2 * P, K * Q**2 / (G**2 * P), 3 * Q**2 * G
    weight = 6 * Q**2 * P

    def kinetic(prefactor, multiplier):
        # Integrate the mixed derivative of the same scalar field by parts.
        return prefactor * dx(multiplier) ** 2 - dx(
            prefactor * multiplier * dx(multiplier)
        )

    pa, pb = 1 / (L * f * D), 1 / (L * q * D)
    check(pa * A * A - weight * Q)
    check(pb * B * B - weight * Q * J / (6 * G))
    check(kinetic(pa, A) - L * (1 + 1 / f) * A * A / D**2 - weight * (4 - 20 * G - J))
    check(kinetic(pb, B) - L * (1 + 1 / q) * B * B / D**2 + weight * J)
    check(L * A * B / D**2 - weight * J)
    check(8 * u * A / (6 * Q**2 * G) - 4 * weight)
    check(4 * u * u / (6 * Q**2 * G) - weight / L)
    check(-2 * Q * dx(u) / u + R + a + 3 * R + a)
    check((-Q * dx(dx(u)) + (R + a) * dx(u)) / u + 4 - 6 * G - (10 - 20 * G - L))
    chi = Q**3 * P * J
    check(kinetic(1 / (Q**2 * P * J), chi) - chi * (4 - 14 * G + J))
    check(q * A * L - 6 * Q**2 * P * J)
    check(f * B * L - 6 * Q**2 * P * J)
    check(-36 * chi * G * P / (12 * K) + 3 * Q**3)

    t, b, j, n, x, k = sp.symbols("t b j n x k", positive=True)
    m = (1 - b) / 3
    L, J = 2 - 2 * m, 2 - 4 * m
    check(-6 * b + 4 - 20 * m + J + 6 * m)
    check(-6 * b + 6 - 28 * m + 10 * m)
    check((b * (n + 1) * (n + 6) - 10 * m).subs(b, 10 / (3 * (n + 3) * (n + 4) - 8)))
    A = sp.Matrix(
        [
            [t + 4 - 20 * m, -sp.sqrt(J * t), 2],
            [-sp.sqrt(J * t), t - 6 * m, 0],
            [2, 0, -(t + 10 - 20 * m - L) / L],
        ]
    )
    check(A.det() + (4 * b + t) * (6 * b + t) * (10 * b + 3 * t - 10) / (2 * (b + 2)))
    check(
        A.minor_submatrix(1, 1).det()
        + (120 * b * b + 38 * b * t + 3 * t * t - 2 * t) / (2 * (b + 2))
    )
    d = x * (1 - x)
    check(d.diff(x) ** 2 + 4 * d - 1)
    check((d**3 * d.diff(x)).diff(x) - 3 * d**2 + 14 * d**3)
    check(
        -d * j * (j - 1)
        - (k + 1) * d.diff(x) * j * x
        - j * (j + 2 * k + 1) * x * x
        + j * (j + k) * x
    )
    # Row margins at t=16 and nonnegative derivative thereafter.
    for row in (
        t - sp.Rational(14, 3) - sp.Rational(6, 5) * sp.sqrt(t),
        t - 2 - sp.Rational(6, 5) * sp.sqrt(t),
        7 * t / 11 - 2,
    ):
        margin = row - (1 + t) / 3
        assert margin.subs(t, 16) > 0 and margin.diff(t).subs(t, 16) > 0
        assert margin.diff(t, 2).is_nonnegative


def root_upper(value):
    """An upper bound rounded up to a multiple of 2**(-60)."""
    assert value >= 0
    return F(1 + isqrt((value.numerator << 120) // value.denominator), 1 << 60)


def constants(n):
    if n < 0:
        raise ValueError("order must be nonnegative")
    b = F(10, 3 * (n + 3) * (n + 4) - 8)
    m = (1 - b) / 3
    L, J = 2 - 2 * m, 2 - 4 * m
    star = 10 * m
    gap = F(1)
    bound = F(9)
    D2 = None
    j = 0
    while True:
        t = b * j * (j + 5)
        if j and j != n + 1:
            gap = min(gap, abs(t - star) / (1 + t))
        if t >= 16:
            break
        a, c, z = t + 4 - 20 * m, t - 6 * m, -(t + 10 - 20 * m - L) / L
        r = J * t  # squared off-diagonal entry
        if j in (0, n + 1):
            det = a * z - 4
            norm2 = (z * z + 8 + a * a) / det**2
            if j:
                assert star == t
                D2 = (1 + t) * (1 + r * (z * z + 4) / det**2)
        else:
            det = (a * c - r) * z - 4 * c
            norm2 = (
                (c * z) ** 2
                + (a * z - 4) ** 2
                + (a * c - r) ** 2
                + 2 * (r * z * z + 4 * c * c + 4 * r)
            ) / det**2
        bound = max(bound, (1 + t) ** 2 * norm2)
        j += 1
    assert D2 and gap > 0 and j > n + 2
    return root_upper(bound), root_upper(D2), gap, star


def passes(params, eps):
    R, D, gap, star = params
    e = (1 + eps) ** 6 - 1
    E = 7 * e + 22 * eps * (1 + e)
    rho = (F(10, 3) * e + 28 * eps * (1 + e)) / gap
    if rho >= 1:
        return False
    nu = e + (1 + e) * rho * root_upper((1 + star) / (1 - rho * rho))
    return R * E + D * nu < 1


def report(n):
    params = constants(n)
    power = 0
    while not passes(params, F(1, 2**power)):
        power += 1
    print(f"order {n} passes (6) for epsilon = 2^(-{power})")
    return power


if __name__ == "__main__":
    verify_identities()
    print("Primitive, quadratic form, reference spectrum and tail identities passed.")
    for order in list(map(int, sys.argv[1:])) or [0, 1, 2, 3, 4, 10, 50, 100, 1000]:
        report(order)
