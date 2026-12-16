"""Rational cap bounds and comparison identities in curvature_comparison.md.

Pass --negative-patch for an Arb proof of a selected negative density.
Pass --numerical for exploratory full-core probes from local census entries.
"""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def cap_bounds():
    d, c, C, R = F(1, 40), F(39, 40), F(21, 20), F(11, 10)
    assert R**2 < 64 * c * d
    assert 50 + 250 * d < 60 and 6 + 60 * d < 8
    assert 10 * C**2 * 60 / (3 * c**3) < 250

    # Volume derivatives on the incoming cap.
    M = F(11, 10)
    assert (10 * (2 * C * M * 60 + C**2 * 200) / (5 * c**3) + 3 * M * 250 / c) < 1700
    assert 250 * M / 2 + 1700 * d / 3 < 200
    assert 200 * d**2 / 12 < F(1, 50)
    assert M**2 * C / (25 * c**3) < F(1, 16)  # f^2 / x^6
    assert F(49, 50) - 2 * d**2 - R * (3 * F(51, 50) + d) / (4 * c) > F(1, 10)
    print("PASS cap localization, base bounds, incoming B > x/10")

    # Outgoing invariant cone, in increasing proper distance.
    h, a, b, w = F(1, 12), F(1, 16), F(1, 12), F(1, 8)
    rho = 8
    assert 8 * R < 9 and 60 * R**2 < 73 and 250 * R**3 < 333

    def rate(j):
        return 1 - 6 * h + j * (F(1, 2) - F(4, rho**2))

    assert a < h * rate(1)
    assert b + F(9, 2 * rho**4) < a * (rate(2) + F(1, 2))
    assert w + (333 * h + 73) / rho**6 < b * (rate(3) + 1)
    assert 10 * b / rho**2 + F(3 * 333, 2 * rho**8) < w * (rate(4) - F(3, 2))
    assert 1 - 6 * h > 0 and F(1, 4) - h == F(1, 6)
    print("PASS outgoing cone face inequalities for rho >= 8")


def identities():
    from sympy import Matrix, Rational as Q, expand, symbols

    r, g, a, b, w, q = symbols("r G a b w q", positive=True)
    X, H, A, E, C = symbols("X H A E C")
    state = Matrix([r, g, a, b, w, q])
    # From (q G_x, q^2 G_xx, q^3 W) and ds = dx/q.
    deriv = Matrix(
        [
            6 * g - 2 - r**2 / 2,
            a,
            r * a / 2 + b,
            r * b + g * w,
            -3 * r * w / 2 - 10 * b,
            r * q / 2,
        ]
    )

    def ds(z):
        return expand(sum(z.diff(t) * d for t, d in zip(state, deriv)))

    assert ds(a / q) / q == b / q**2
    assert ds(b / q**2) / q == g * w / q**3
    assert expand(ds(q**3 * w) / q + 10 * q**2 * b) == 0
    rhs = deriv[:5, :].jacobian(state[:5, :]) * Matrix([X, H, A, E, C])
    assert rhs == Matrix(
        [
            -r * X + 6 * H,
            A,
            r * A / 2 + a * X / 2 + E,
            r * E + b * X + g * C + w * H,
            -3 * r * C / 2 - 3 * w * X / 2 - 10 * E,
        ]
    )
    Z = q ** Q(1, 2) * w
    V = 35 * g / 2 - Q(5, 2) - 35 * r**2 / 16
    assert expand(ds(ds(Z)) + V * Z) == 0
    assert expand(V.diff(g) * H + V.diff(r) * X - 35 * (H - r * X / 4) / 2) == 0
    print("PASS rescaled base, full variation and mode equations")

    i, j, k, v, B = symbols("i j k v B")
    M = Matrix([[i, j], [j, k]])
    J = Matrix([[0, 1], [-v, 0]])
    dM = Matrix([[B + 2 * v * j, v * k - i], [v * k - i, -2 * j]])
    assert dM + J.T * M + M * J == Matrix([[B, 0], [0, 0]])
    assert expand(dM[0, 0] * k + dM[1, 1] * i - 2 * j * dM[0, 1]) == B * k
    print("PASS core quadratic form and determinant equations")


def negative_patch():
    """Interval test at the selected order-four switch from equal_switch.py."""
    from equal_switch import proof, STEPS
    from verify_odd_peaks import B, Jet, SIGMA, var, chart, tails, with_error

    box, _, _, _ = proof()
    assert sum(STEPS) == 32
    assert box[0] * box[2] ** 3 * abs(box[3]) > box[4] * box[6] ** 3 * abs(box[7])
    g, u, k, e = var(box[:4])
    state = g, u, Jet(0), k, Jet(1), -3 * k / 10
    integral = B(0)
    n, N = 64, 84

    def poly(coeff, err, t):
        val = coeff[-1]
        for c in reversed(coeff[:-1]):
            val = val * t + c
        return val + B(0, err)

    for i, s in enumerate(STEPS + [1] * 7):
        h = B(s) / 32
        T = chart(state, e, h, N, i == 0)
        G, Q, W, Y = T
        err = tails(T, e, h, N, i == 0)
        qpoly = [z.v for z in Q]
        upoly = [z.d[1, 0] for z in Q]
        if i == 0:
            assert qpoly[0] == 0 and all(z == 0 for z in upoly[:3])
            qpoly, upoly = qpoly[1:], upoly[3:]
        for j in range(n):
            t = B(2 * j + 1, 1) / (2 * n)
            q = poly(qpoly, err[2], t)
            u = poly(upoly, err[2] / SIGMA, t)
            assert q > 0
            if i == 0:
                lo, hi = B(j) / n, B(j + 1) / n
                weight = (hi**2 * hi.sqrt() - lo**2 * lo.sqrt()) * 2 / 5
            else:
                weight = B(1) / n
            integral += h * weight * u / (2 * q * q.sqrt())
        end = (
            sum(G),
            sum(j * z for j, z in enumerate(G)) / h,
            sum(Q),
            sum(j * z for j, z in enumerate(Q)) / h,
            sum(W),
            sum(Y),
        )
        state = [with_error(z, b) for z, b in zip(end, err)]
    G, Gx, Q, R, W, _ = state
    q = Q.v.sqrt()
    f = q * integral
    H = G.d[1, 0] + f * Gx.v
    X = (R.d[1, 0] + f * (6 * G.v - 2)) / q - R.v * (Q.d[1, 0] + f * R.v) / (2 * q**3)
    density = (H - R.v * X / (4 * q)) / k.v
    assert -5 < density < -4 and W.v * e.v > 193 and q > B("0.16")
    print(
        "PASS selected order-four density B, common W and q",
        density.str(8),
        (W.v * e.v).str(8),
        q.str(8),
    )


def numerical():
    """Double-precision checks only. No enclosure of the roots or ODE errors."""
    import csv
    import gzip
    import numpy as np
    from scipy.integrate import solve_ivp
    from scipy.optimize import brentq
    from variation_numerical import CENSUS, half

    def jets(y, K):
        q, R, U, h, p, v = y[:6]
        r = R / q
        G = np.exp(U / 2 + h)
        L = np.exp(-U / 2 - 3 * h)
        J = K * np.exp(-U / 2 + 3 * h)
        F, d = p / 2 + v, p / 2 - v
        a = G * F
        b = G * (2 * G + L - 2 + F**2 - r * F)
        # Cubic determinant as in pencil_sign.py.
        w = 2 * G * (r - 2 * F) - ((r - F) * ((F - d) * (d - r) - J) - L * (d - r))
        return np.array([r, G, a, b, w])

    def test(row):
        g, P, gr, pr, K = (float(row[k]) for k in ("g", "p", "g_right", "p_right", "K"))

        def weight(g, P):
            return abs(2 * g * (1 - g) * (P - g) - K / (2 * P))

        if weight(g, P) < weight(gr, pr):
            g, P = gr, pr
        D = K / (2 * g * P)
        eta = 1 + 2 * (1 - g) * P / D
        sol = half(g, P, K, -8)
        hi = sol.t[-1]
        lo = brentq(lambda t: sol.sol(t)[1] - 8 * sol.sol(t)[0], 1e-3, hi)

        # Positive multiple P times the normalized derivative in the note.
        def tangent(y):
            return y[12:18] - 0.5 * y[6:12] + eta * y[18:24]

        def fields(t):
            y = sol.sol(t)
            q, R, U, h = y[:4]
            dq, dR, dU, dh = tangent(y)[:4]
            r = R / q
            X = (dR - r * dq) / q
            G = np.exp(U / 2 + h)
            H = G * (dU / 2 + dh)
            return H - r * X / 4, 17.5 * G - 2.5 - 35 * r * r / 16

        y = sol.y[:, -1]
        j = (
            jets(y[:6] + 1j * 1e-20 * tangent(y), K * (1 + 1j * 1e-20 * eta)).imag
            / 1e-20
        )
        assert j[0] > 0
        ratios = np.abs(j[1:]) / j[0] * np.array([12 / 8, 16 / 64, 12 / 512, 8 / 4096])
        assert np.max(ratios) < 1

        def ode(t, v):
            B, V = fields(t)
            a, b, c, _ = v
            return [B + 2 * V * b, V * c - a, -2 * b, B * c]

        out = solve_ivp(
            ode, (lo, hi), [0, 0, 0, 0], rtol=2e-9, atol=1e-13, method="DOP853"
        )
        assert out.success
        a, b, c, det = out.y[:, -1]
        assert c > 0 and det > 0 and a * c > b * b
        B, V = fields(out.t)
        return [
            int(row["n"]),
            np.max(ratios),
            det / (a * c),
            B.min(),
            np.any((B < -1e-6) & (V < 0)),
            abs(1 - (a * c - b * b) / det),
        ]

    with gzip.open(CENSUS, "rt") as src:
        rows = list(csv.DictReader(src))
    sample = [rows[i] for i in np.linspace(0, len(rows) - 1, 256, dtype=int)]
    a = np.array([test(row) for row in sample])
    print("Exploratory core and cap tests by order", np.bincount(a[:, 0].astype(int)))
    print("Maximum terminal cone ratio", max(a[:, 1]))
    print("Minimum normalized core determinant", min(a[:, 2]))
    print("Negative B below -1e-6 sampled", sum(a[:, 3] < -1e-6))
    print("Negative B below -1e-6 sampled where V < 0", int(sum(a[:, 4])))
    print("Largest relative determinant consistency error", max(a[:, 5]))
    extra = next(
        row
        for row in rows
        if int(row["n"]) == 5
        and float(row["K"]) == 0.0003
        and float(row["g"]) == 0.125
        and float(row["p"]) < 0.002
    )
    print("Separate negative-potential probe", test(extra))


if __name__ == "__main__":
    import sys

    cap_bounds()
    identities()
    if "--negative-patch" in sys.argv:
        negative_patch()
    if "--numerical" in sys.argv:
        numerical()
