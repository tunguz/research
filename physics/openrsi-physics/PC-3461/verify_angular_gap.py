"""Algebra checks for ANGULAR_GAP.md. Requires SymPy."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def check():
    x, m, a, z, K, c = sp.symbols("x m a z K c", real=True)
    g = m + a * (2 * x - 1)
    q = x * (1 - x) * (1 - 3 * m - a * (2 * x - 1))
    assert sp.expand(sp.diff(q, x, 2) - 6 * g + 2) == 0
    left, right = sp.diff(q, x).subs(x, 0), -sp.diff(q, x).subs(x, 1)
    assert sp.expand((2 - left - right) / 6 - m) == 0
    assert sp.expand((left - right) / 2 - a) == 0
    assert sp.integrate(g, (x, 0, 1)) == m
    assert sp.integrate(3 * (2 * x - 1) * g, (x, 0, 1)) == a

    # Positive definiteness of the two-variable remainder.
    A, C = sp.symbols("A C", real=True)
    r = sp.Rational
    assert r(17, 48) ** 2 > r(1, 8)
    upper = A**2 / 2 + r(17, 96) * A * (A + C) + (A + C) ** 2 / 16
    gap = r(4, 5) * (A**2 + 2 * C**2 / 3) - upper
    H = sp.hessian(gap, (A, C))
    assert H[0, 0] > 0 and H.det() > 0

    # Taylor coefficients and their second primitives at the reference.
    P = z + c / z
    L = P / z
    f = 6 * z / L
    j = K / P**3
    assert sp.cancel(f**3 * j / 216 - K / L**6) == 0
    assert sp.cancel(1 / (2 * f * L) - 1 / (12 * z)) == 0
    assert sp.cancel(1 / (6 * j * L) - z * P**2 / (6 * K)) == 0

    def dv(expr):
        return sp.cancel(2 * a * sp.diff(expr, z) / L)

    S = (2 * a) ** 2 / (6 * K)
    assert sp.cancel(dv(dv(1 / (12 * z))) - S * j) == 0
    assert sp.cancel(dv(dv(z * P**2 / (6 * K))) - S * f) == 0

    # The limiting mode matrix and the output of the four-state system.
    gamma = sp.symbols("gamma", positive=True)
    omega2 = (25 - 35 * m) / 4
    M = sp.Matrix([[2 * gamma, 1], [-10 * m, -3 * gamma]])
    t = sp.symbols("t")
    polynomial = sp.expand(M.charpoly(t).as_expr() - (t + gamma / 2) ** 2 - omega2)
    assert sp.expand(polynomial.subs(gamma**2, 3 * m - 1)) == 0
    # For u=G−l, the first four output derivatives are triangular in
    # u, u_s, Gamma_1, Gamma_2 even when the coefficients vary.
    s = sp.symbols("s")
    G, R, V = [sp.Function(n)(s) for n in ("G", "R", "V")]
    system = sp.Matrix(
        [[0, 1, 0, 0], [0, R / 2, G, 0], [0, 0, R - V, 1], [0, 0, -10 * G, -3 * R / 2]]
    )
    rows = [sp.Matrix([[1, 0, 0, 0]])]
    for _ in range(3):
        rows.append(rows[-1].diff(s) + rows[-1] * system)
    assert sp.Matrix.vstack(*rows).det() == G**2


if __name__ == "__main__":
    check()
    print(
        "PASS slopes, integral bounds, Taylor cancellation, limiting frequency and mode recovery."
    )
