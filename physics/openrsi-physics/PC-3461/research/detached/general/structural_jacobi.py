"""Exact resonance calibration and floating-point checks for structural_jacobi.md."""

from pathlib import Path
import csv
import gzip
import json

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp


M = sp.Matrix(
    [
        [sp.Rational(1, 2), 1, 0, 0],
        [1, sp.Rational(4, 3), 1, 0],
        [0, 1, -2, 1],
        [0, 0, 1, -2],
    ]
)
B = sp.Matrix([0, 0, 1, -1])
T = sp.Matrix([[0, 0, 0], [1, 0, 0], [-1, 1, 0], [0, -1, 1]])
H = M * B


def calibration():
    m, x = sp.symbols("m x")
    b, a = 1 - 3 * m, 6 - 8 * m
    c = sp.Matrix([-4, 6 * m, 2 - 2 * m, 2 - 4 * m])
    assert H == T * sp.Matrix([1, -2, 1])
    assert (M * c + 2 * b * sp.ones(4, 1)).expand().is_zero_matrix
    assert (M * sp.diag(*c) * H + a * H - 6 * m * sp.ones(4, 1)).expand().is_zero_matrix
    assert sp.cancel(sp.diff(a / b, m) - 10 / b**2) == 0
    assert sum(c).expand() == 0 and (c.dot(H)).expand() == 0
    # xi_v = 6 x + d(log |c|)/dm
    mix = sum((6 * x * c[i] + c[i].diff(m)) * H[i] ** 2 for i in range(4))
    assert (mix - (36 * a * x - 48)).expand() == 0
    assert sp.cancel(b * mix.subs(x, 1 / (2 * b)) - 60) == 0
    # Independent exact quadrature of the mixed entry.
    for j in range(3, 15):
        r = j * (j + 1)
        mm = sp.Rational(r - 6, 3 * r - 8)
        bb = b.subs(m, mm)
        leg = sp.legendre(j, 1 - 2 * bb * x)
        poly = sp.Poly(mix.subs(m, mm) * leg**2, x)
        assert poly.integrate().eval(1 / bb) == 60 / (bb**2 * (2 * j + 1))
    print("Exact identities and mixed entry at resonances n=0..11 passed.")


mat = np.asarray(M, float)
tmat = np.asarray(T, float)
resid = np.asarray(B, float).ravel()


def shoot(y):
    """Direct log IVP and its first and second variations in log data."""
    g, p, d = y
    left = np.array([np.log(4), np.log(6) + g, p - g, np.log(2) + d - p])
    x0 = np.zeros((4, 13))
    x0[:, 0] = left - 36
    x0[:, 1:4] = tmat
    v0 = np.zeros_like(x0)
    v0[:, 0] = 1

    def rhs(t, data):
        fields, vel = data.reshape(2, 4, 13)
        c = density(fields[:, 0])
        xi = fields[:, 1:4]
        source = fields.copy()
        source[:, 0] = 1
        source[:, 4:] += (xi[:, None, :] * xi[:, :, None]).reshape(4, 9)
        return np.stack([vel, mat @ (c[:, None] * source)]).ravel()

    def tail(t, data):
        return data[:52:13].max() + 36

    tail.terminal = True
    tail.direction = -1
    ivp = solve_ivp(
        rhs,
        (-36, 1.0e5),
        np.stack([x0, v0]).ravel(),
        events=tail,
        dense_output=True,
        method="DOP853",
        rtol=3.0e-13,
        atol=3.0e-15,
    )
    assert ivp.status == 1
    data = resid @ ivp.y[52:, -1].reshape(4, 13)
    return ivp, data[0], data[1:4], data[4:].reshape(3, 3)


def density(X):
    value = np.exp(X)
    value[0] *= -1
    return value


def dual(ivp, other=None):
    """Backward quadratures for m and B. Here m = -w'(-infty)."""

    def rhs(t, data):
        fields = ivp.sol(t)[:52].reshape(4, 13)
        xi = fields[:, 1:4]
        z = mat @ data[:4]
        mu = density(fields[:, 0]) * z
        chord = 0.0
        if other is not None:
            diff = other.sol(t)[:52:13] - fields[:, 0]
            chord = mu @ (np.expm1(diff) - diff)
        return np.concatenate(
            [data[4:8], mu, (xi.T @ (mu[:, None] * xi)).ravel(), [mu @ (z * z), chord]]
        )

    out = solve_ivp(
        rhs,
        (ivp.t[-1], -36),
        np.r_[resid, np.zeros(15)],
        method="DOP853",
        rtol=5.0e-13,
        atol=5.0e-15,
    )
    assert out.success
    masses = -out.y[4:8, -1]
    alpha = (mat @ out.y[:4, -1])[1] - (mat @ out.y[:4, -1])[0]
    return masses, -out.y[8:17, -1].reshape(3, 3), -out.y[17, -1], alpha, -out.y[18, -1]


def examples():
    records = {}
    path = Path(__file__).resolve().parents[2] / "census_roots.csv.gz"
    with gzip.open(path, "rt") as stream:
        for row in csv.DictReader(stream):
            if row["accepted"] != "1":
                continue
            pair = int(row["n"]), int(row["initial_sign"])
            k, g, p = map(float, (row["K"], row["g"], row["p"]))
            if g > 0.05 and k > records.get(pair, (0,))[0]:
                records[pair] = k, g, p
    assert len(records) == 12
    print("n sign    K           g          |F|       err N      err B     inertia B")
    for (n, sign), (k, g, p) in sorted(records.items()):
        ivp, f, normal, form = shoot(np.log([g, p, k / (2 * g * p)]))
        masses, dual_form, *_ = dual(ivp)
        err_n = max(abs(masses.sum()), np.linalg.norm(normal - tmat.T @ masses))
        err_b = np.linalg.norm(dual_form - form) / max(1, np.linalg.norm(form))
        inertia = "".join("+" if e > 0 else "-" for e in np.linalg.eigvalsh(form))
        print(
            f"{n} {sign:+2}  {k:11.8f} {g:11.8f} {abs(f):10.2g} "
            f"{err_n:10.2g} {err_b:10.2g}    {inertia}"
        )
        assert abs(f) < 1.0e-6 and err_n < 1.0e-6 and err_b < 1.0e-6


def angular_support():
    # A known symmetric angular critical point. At x=1 sum the coefficients.
    path = Path(__file__).resolve().parents[2] / "spectrum" / "profiles.json"
    peak = json.loads(path.read_text())["n1_1.37258"]
    k, g, p = peak["K"], sum(peak["G"]), sum(peak["P"])
    y = np.log([g, p, k / (2 * g * p)])
    ivp, f, n, h = shoot(y)
    delta = np.array([0.0005, -0.0001, -0.0007])
    # Ensure that the second shot reaches at least the same terminal time.
    other, f2, *_ = shoot(y + delta)
    if other.t[-1] < ivp.t[-1]:
        delta *= -1
        other, f2, *_ = shoot(y + delta)
    assert other.t[-1] >= ivp.t[-1]
    m, _, cubic, alpha, chord = dual(ivp, other)
    u = np.array([1.0, -2.0, 1.0])
    error = abs(cubic - alpha**2 * (u @ h @ u))
    chord_error = abs(f2 - f - n @ delta - chord)
    print(
        f"Peak N1={n[0]:.9g}, J3={cubic:.9g}, alpha={alpha:.9g}, "
        f"cubic error={error:.2g}, chord error={chord_error:.2g}."
    )
    assert abs(f) < 1.0e-9 and max(abs(n - n[0])) < 1.0e-9
    assert n[0] * cubic > 0 and error < 1.0e-8 and chord_error < 1.0e-9


def folds():
    """Local Newton diagnostics seeded by the census contrast maxima."""
    u = np.array([1.0, -2.0, 1.0])
    levels = (0.024, 0.038, 0.041, 0.042)
    records = {}
    path = Path(__file__).resolve().parents[2] / "census_roots.csv.gz"
    with gzip.open(path, "rt") as stream:
        for row in csv.DictReader(stream):
            j = int(row["n"])
            if (
                row["accepted"] != "1"
                or j >= len(levels)
                or float(row["K"]) != levels[j]
            ):
                continue
            g, p, r, q = map(
                float, (row["g"], row["p"], row["g_right"], row["p_right"])
            )
            contrast = np.log(g * g * p / (r * r * q))
            if contrast > records.get(j, (-np.inf,))[0]:
                records[j] = contrast, g, p
    print("fold seed n   K     contrast   L_t       N3 J3     B0 J3   cubic err")
    for j, k in enumerate(levels):
        _, g, p = records[j]
        y = np.log([g, p, k / (2 * g * p)])
        for _ in range(10):
            ivp, f, n, h = shoot(y)
            g, p, d = np.exp(y)
            s = 2 * (1 - g) * (p - g) - d
            ds = np.r_[-2 * g * (p + 1 - 2 * g), 2 * (1 - g) * p, -d]
            hs = np.diag(ds)
            hs[0, 0] += 4 * g * g
            hs[0, 1] = hs[1, 0] = -2 * g * p
            # Differentiate F/S so Newton does not target the affine family.
            grad = (n - (f / s) * ds) / s
            form = (h - (f / s) * hs - np.outer(ds, grad) - np.outer(grad, ds)) / s
            if abs(f / s) + abs(u @ grad) < 1.0e-8:
                break
            correction = np.linalg.solve(
                np.vstack([grad, u @ form, np.ones(3)]), np.r_[f / s, u @ grad, 0.0]
            )
            assert np.linalg.norm(correction) < 0.15
            y -= correction
        else:
            raise AssertionError("Fold solver failed")
        _, _, cubic, alpha, _ = dual(ivp)
        b0 = n[1] - n[2]
        lt = -n[2] / b0
        err = abs(cubic - alpha**2 * (u @ h @ u))
        end = ivp.y[:52:13, -1]
        log_r = end[1] - end[0] + np.log(2 / 3)
        log_q = end[2] - end[0] + np.log(4) + log_r
        contrast = 2 * y[0] + y[1] - 2 * log_r - log_q
        print(
            f"{j:7}   {k:.3f} {contrast:10.6f} {lt:9.4f} {n[2]*cubic:10.5f} "
            f"{b0*cubic:9.5f} {err:9.2g}"
        )
        assert contrast > 0 and b0 * cubic > 0 and lt < 0 and err < 1.0e-6


if __name__ == "__main__":
    calibration()
    examples()
    angular_support()
    folds()
