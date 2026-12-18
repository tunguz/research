"""Check the response identity and all-order bounds in pencil_sign.md."""

from fractions import Fraction as F
from math import comb
from sympy import Function, Rational, diff, factor, simplify, sqrt, symbols

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def identities():
    s, k, z, tau, w = symbols("s k z tau w", positive=True)
    M, q = (Function(v)(s) for v in ("M", "q"))
    r, H = 2 * diff(q, s) / q, diff(M, s) / q**2
    X = 6 * M / q**2
    assert simplify(diff(X, s) + r * X - 6 * H) == 0
    B = q * diff(M / q**3, s)
    assert simplify(35 * H / 2 - 35 * r * X / 8 - 35 * B / 2) == 0
    Z = (k / 2) ** Rational(7, 2) * w * z ** Rational(7, 2)
    dZ = (
        -2
        * (4 / k) ** 3
        * (k / 2) ** Rational(7, 2)
        * tau
        * z ** Rational(-5, 2)
        / sqrt(3)
    )
    assert (
        simplify(-diff(Z, z) * dZ + Z * diff(dZ, z) - 2 * sqrt(3) * k**4 * w * tau) == 0
    )
    print("PASS proper-distance potential variation and singular endpoint residue")


def tangents():
    lam, p, D = symbols("lambda p D", positive=True)
    b = 10 / (3 * lam - 8)
    m = (1 - b) / 3
    a = (lam - 6) / (4 * (lam - 1))
    Cp = 4 * (1 - m) * p / (b**2 * lam * (lam - 2))
    Cd = 2 * D / (b**2 * lam * (lam - 2))
    assert factor(10 * m / b - lam + 6) == 0
    assert factor(Cp * b * lam * (1 + a) - p) == 0
    assert factor(Cp * b**2 * lam * (lam - 2) / 2 - 2 * (1 - m) * p) == 0
    assert factor(Cd * b**2 * lam * (lam - 2) / 2 - D) == 0
    y = symbols("y", real=True)
    u = Function("u")(y)
    E = u**2 + (1 - y * y) * diff(u, y) ** 2 / (lam - 2)
    uy = (4 * y * diff(u, y) - (lam - 2) * u) / (1 - y * y)
    assert (
        simplify(
            diff(E, y).subs(diff(u, y, 2), uy) - 6 * y * diff(u, y) ** 2 / (lam - 2)
        )
        == 0
    )
    # d/dtheta of sin(theta)^3/(1+2 cos(theta)) minus sin(theta)^2
    assert (
        factor(
            3 * y / (1 + 2 * y)
            + 2 * (1 - y * y) / (1 + 2 * y) ** 2
            - 1
            - (1 - y) / (1 + 2 * y) ** 2
        )
        == 0
    )
    print("PASS two Legendre tangents, Sonin energy and comparison mass")


def product(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def bern(a, degree=None):
    if degree is None:
        degree = len(a) - 1
    return [
        sum(a[j] * F(comb(i, j), comb(degree, j)) for j in range(min(i + 1, len(a))))
        for i in range(degree + 1)
    ]


def uniform():
    for degree in (7, 8):
        # Evaluate coefficients of powers of t/6 in the Bernstein basis in 30/lambda.
        term = [F(1)]
        coefficients = []
        for j in range(degree + 1):
            coefficients.append(bern(term, degree))
            k = j + 1
            term = product(term, [F(-6, k * (k + 1)), F(1, 5)])
        for col in zip(*coefficients):
            controls = bern(col)
            endpoint = sum(col)
            slope = sum(j * x for j, x in enumerate(col)) / 6
            if degree == 7:
                assert min(controls) >= -F(103, 625) > -F(1, 5)
                assert endpoint >= -F(1, 6) and slope >= -F(1, 70)
            else:
                assert all(
                    x <= 1 - F(3 * i, 5 * degree) for i, x in enumerate(controls)
                )
                assert endpoint <= F(1, 6) and slope <= F(1, 70)
    assert F(1, 36) + 6 * F(15, 14) / 70**2 < F(1, 25)
    assert F(6, 29) - F(1, 5) == F(1, 145)
    assert 8 * 2 * 145 == 2320 and 8 * 2 * 2 * 10 == 320
    print("PASS uniform bounds on normalized Legendre derivatives for all l >= 5")


def small():
    # H_p/C_p in powers of 2y for 0 <= y <= 1/2
    for poly, lo, hi in [
        ([F(20, 11), F(15, 44), 0, F(-5, 16)], F(7, 4), F(9, 4)),
        ([F(5, 8) + F(35, 19), F(-35, 38), F(15, 16), 0, F(-35, 128)], F(2), F(5, 2)),
    ]:
        controls = bern(poly)
        assert lo <= min(controls) <= max(controls) <= hi
        assert lo - F(3, 4) * hi >= F(1, 16) > F(10, 2320)
    assert min(F(3, 22) + F(1, 16), F(7, 38) - F(5, 32)) > F(1, 145)
    print("PASS remaining two elementary polynomials")


def numeric():
    """Floating-point quadrature compared with the independent cut calculation."""
    import csv
    import gzip
    import numpy as np
    from variation_numerical import half, compare, CENSUS

    with gzip.open(CENSUS, "rt") as fp:
        rows = list(csv.DictReader(fp))
    worst = 0.0
    signed = 0
    for n in range(6):
        for side in (1, -1):
            row = next(
                r
                for r in rows
                if int(r["n"]) == n
                and int(r["initial_sign"]) == side
                and float(r["K"]) == 0.024
                and float(r["g"]) == 0.21
            )
            g, P, gr, pr, K = (
                float(row[k]) for k in ("g", "p", "g_right", "p_right", "K")
            )
            _, _, (v, u, _, t) = compare(g, P, gr, pr, K)
            star = -10 / 3 * (K / (2 * gr * pr) - 2 * (1 - gr) * (pr - gr))
            target = -star * 2 * np.sqrt(3) * np.array([t + u - v / 2, t])
            sol = half(g, P, K, -100.0)
            # Get the scale at r=+4 in right-inward orientation.
            left = half(g, P, K, -4.0)
            right = half(gr, pr, K, 4.0)
            k = left.y[0, -1] / right.y[0, -1]
            a, w = np.polynomial.legendre.leggauss(12)
            h = np.diff(sol.t) / 2
            s = sol.t[:-1] + h * (1 + a[:, None])
            y = sol.sol(s.ravel()).reshape((26,) + s.shape)
            q, R, U, H, p, z = y[:6]
            r = R / q
            G = np.exp(U / 2 + H)
            L = np.exp(-U / 2 - 3 * H)
            J = K * np.exp(-U / 2 + 3 * H)
            A = q * (p / 2 + z)
            d = q * (p / 2 - z)
            # Third spectral invariant of the cubic pencil.
            det = (R - A) * ((A - d) * (d - R) - q * q * J) - q * q * L * (d - R)
            S = 2 * q * q * G * (R - 2 * A) - det
            Z2 = S * S / q**5

            def density(delta):
                dq, dR, dU, dh = delta[:4]
                return G * (dU / 2 + dh) - r * (dR - r * dq) / (4 * q)

            B = np.array(
                [density(y[12:18] + y[18:24] - y[6:12] / 2), density(y[18:24])]
            )
            values = 35 / (2 * k) * np.sum(h * w[:, None] * Z2 * B, axis=(1, 2))
            error = np.max(abs(values / target - 1))
            signed += int(np.min(B.sum(axis=0)) < -0.001)
            assert error < 1e-6 and np.all(target > 0)
            worst = max(worst, error)
    print("Numerical quadrature of both jet responses, worst relative error", worst)
    print(
        "Count of sampled radial density factors taking negative values below -0.001",
        signed,
    )


if __name__ == "__main__":
    identities()
    tangents()
    uniform()
    small()

    import sys

    if "--numerical" in sys.argv:
        numeric()
