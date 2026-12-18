"""Floating-point controls for variation.md on both sides of resonance.

Requires NumPy, SciPy, and the repository census. This is not a certificate.
"""

from pathlib import Path
import csv
import gzip
import math
import numpy as np
from scipy.integrate import solve_ivp

CENSUS = Path(__file__).resolve().parents[2] / "census_roots.csv.gz"


def potentials(U, h, K):
    G = np.exp(U / 2 + h)
    L = np.exp(-U / 2 - 3 * h)
    J = K * np.exp(-U / 2 + 3 * h)
    D = 6 * G + L + J - 4
    H = G + (J - L) / 2
    return G, D, H


def half(g, P, K, target):
    eps = 1e-5
    h0 = -math.log(P) / 2
    U0 = math.log(g * g * P)

    def initial(U, h, K=K):
        G, D, H = potentials(U, h, K)
        C = 6 * G - 2
        return np.array(
            [
                eps / 2 + C * eps**3 / 24,
                1 + C * eps**2 / 4,
                U + D * eps**2 / 4,
                h - H * eps**2 / 4,
                D * eps / 2,
                -H * eps / 2,
            ]
        )

    step = 1e-24
    # Regular half in proper distance, followed by the h,U,log K tangents
    # and the volume coordinate together with its h tangent.
    state = np.concatenate(
        [
            initial(U0, h0),
            initial(U0, h0 + 1j * step).imag / step,
            initial(U0 + 1j * step, h0).imag / step,
            initial(U0, h0, K * (1 + 1j * step)).imag / step,
            [eps**2 / 4, 0],
        ]
    )

    def derivative(s, a):
        q, R, U, h, p, y = a[:6]
        G, D, H = potentials(U, h, K)
        C = 6 * G - 2
        r = R / q
        val = np.array([R / 2, q * C, p, y, D - r * p / 2, -H - r * y / 2])
        jac = np.array(
            [
                [0, 0.5, 0, 0, 0, 0],
                [C, 0, 3 * G * q, 6 * G * q, 0, 0],
                [0, 0, 0, 0, 1, 0],
                [0, 0, 0, 0, 0, 1],
                [r * p / (2 * q), -p / (2 * q), C - D / 2, 6 * H, -r / 2, 0],
                [
                    r * y / (2 * q),
                    -y / (2 * q),
                    H / 2 - G,
                    8 * G - 6 - 1.5 * D,
                    0,
                    -r / 2,
                ],
            ]
        )
        tangent = jac @ a[18:24]
        J = K * np.exp(-U / 2 + 3 * h)
        tangent[4] += J
        tangent[5] -= J / 2
        return np.concatenate((val, jac @ a[6:12], jac @ a[12:18], tangent, [q, a[6]]))

    def section(s, a):
        return a[1] - target * a[0]

    section.terminal = True
    section.direction = -1
    sol = solve_ivp(
        derivative,
        (eps, 100.0),
        state,
        method="DOP853",
        rtol=2e-12,
        atol=2e-14,
        dense_output=True,
        events=section,
    )
    assert sol.status == 1
    return sol


def cut(sol, t, sign):
    field = sol.sol(t)
    base, X, Z, T = field[:24].reshape((4, 6))
    volume = field[24:]
    q, R, U, h, p, y = base

    def fields(x):
        dq, dR, dU, dh, dp, dy = x
        return np.array([sign * (dR - R * dq / q) / q, dU, dh, sign * dp, sign * dy])

    return (
        q,
        np.array([sign * R / q, U, h, sign * p, sign * y]),
        fields(X),
        fields(Z),
        fields(T),
        volume[0],
        sign * volume[1],
        X[0] / q,
    )


def compare(g, p, gr, pr, K, total=None):
    left = half(g, p, K, -4.0)
    right_end = half(gr, pr, K, 4.0)
    if total is None:
        total = left.t[-1] + right_end.t[-1]
    right = half(gr, pr, K, -4.0)
    vals = []
    err = []
    for ratio in [0.4, 0.5, 0.6]:
        t = ratio * total
        assert t < left.t[-1] and total - t < right.t[-1]
        q, A, a, z, T, x, _, _ = cut(left, t, 1)
        qr, B, b, w, _, _, dx, dq = cut(right, total - t, -1)
        err.append(abs(A - B).max())
        kr = q / qr
        Z = z + w / kr

        def omega(x, y):
            r, u, h, v, f = x
            R, U, H, V, F = y
            return q * (6 * (f * H - F * h) - (r - v / 2) * U + (R - V / 2) * u)

        # q times the proper-time shift of the right field equals -kr*dx.
        # The exterior expression includes the volume correction explicitly.
        r, U, h, p, y = A
        dr, dU, dh, dp, dy = b
        potential = q * (p / 2 - y - 2 * r / 3) + 2 * x / 3
        dpotential = (
            q * dq * (p / 2 - y - 2 * r / 3)
            + q * (dp / 2 - dy - 2 * dr / 3)
            + 2 * kr * dx / 3
        )
        Ct = q * (2 * T[3] + 6 * y * T[2] - (r - p / 2) * T[1])
        angle_t = omega(b, T) + dq * Ct - dpotential
        err.append(abs(Ct - potential - 2 / 3))
        vals.append([kr, omega(b, a), omega(b, Z), omega(a, Z), angle_t])
    vals = np.array(vals)
    diff = abs(vals - vals[1]).max()
    kr = vals[1, 0]
    return max(err), diff, vals[1, 1:] / (2 * math.sqrt(3) * kr)


def controls():
    worst = 0
    for n in (0, 1, 2, 3, 4, 5, 7, 9, 11, 15):
        for delta in (-0.25, 0, 0.25):
            nu = n + 3 + delta
            lam = nu * (nu + 1)
            m = (lam - 6) / (3 * lam - 8)
            P = 2 * m * (1 - m)
            K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
            total = math.pi / math.sqrt(1 - 3 * m)
            err, diff, X = compare(m, P, m, P, K, total)
            a = m / (4 - 2 * m)
            grad_t = (1 - m) * (1 - 2 * m) / ((2 - m) * (3 - 4 * m))
            spec = (
                math.sqrt(3)
                / math.pi
                * math.sin(math.pi * nu)
                * np.array([1, a, -a, grad_t])
            )
            worst = max(worst, abs(X - spec).max(), err, diff)
    print("Homogeneous controls, maximum absolute discrepancy", worst)
    assert worst < 1e-6


def samples():
    with gzip.open(CENSUS, "rt") as f:
        rows = list(csv.DictReader(f))
    for n in range(6):
        for sign in (1, -1):
            choices = [
                r for r in rows if int(r["n"]) == n and int(r["initial_sign"]) == sign
            ]
            row = min(
                choices,
                key=lambda r: abs(float(r["K"]) - 0.024)
                + abs(float(r["g"]) - 0.21) / 10,
            )
            g, p, gr, pr, K = [
                float(row[k]) for k in ("g", "p", "g_right", "p_right", "K")
            ]
            err, diff, X = compare(g, p, gr, pr, K)
            v, U, _, t = X
            independent = (t + 2 * U, t + U - v / 2, t)
            print(
                n,
                sign,
                K,
                g,
                "coincidence %.2g, drift %.2g, jet derivatives %.6g %.6g %.6g"
                % (err, diff, *independent),
            )
            assert err < 1e-6 and diff < 1e-4


if __name__ == "__main__":
    controls()
    samples()
