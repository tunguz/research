"""Evaluate nonlinear radial approximants away from the horizon."""

import csv
import numpy as np
from scipy.special import roots_legendre
from gram import einstein as gram_equations, normalized, spin_density
from shoot import (
    Recurrence,
    CASES,
    SPECTRUM,
    HERE,
    basis,
    horizon,
    load,
    metric,
    synthesize,
    shifted,
    einstein,
    W,
)
from shoot_wall import wall, quotient
from scipy.integrate import solve_ivp


def evaluate(obj, x, radii, degrees):
    """Evaluate the metric and full Einstein residual on an independent angular mesh."""
    fr, h = horizon(obj.tau, x)
    b = basis(x, obj.n)
    raw = [metric(fr, h, 0)] + [metric(fr, synthesize(c, b), p) for p, c in enumerate(obj.coeff, 1)]
    out = {}
    for rho in radii:
        z = rho / (obj.scale + rho) if obj.scale else rho
        a = 1 - z if obj.scale else 1
        Y = [np.zeros_like(v) for v in raw[0]]
        for j, t in enumerate(raw):
            for dest, r in zip(Y, t):
                dest += z**j * r
            if obj.scale:
                for k in (1, 2):
                    for dest, r in zip(Y, shifted(t, j, k)):
                        dest += z ** (j + k) * r
            if j in degrees:
                g = Y[0].copy()
                R, _ = einstein(np.linalg.inv(g), [], Y)
                out[rho, j] = (g / a**W, R / a**W)
    return out


def kerr(radii):
    s = 1.4
    d = s * s * (1 + 2 * s)
    ma = np.sqrt(2 * s * (1 + s) ** 2 * d)
    b = lambda x: x + d / x
    om = lambda x: ma / (x * x + d)
    chi = np.sqrt(b(s)) * (2 / s - 1 / (1 + s)) / 2
    X = solve_ivp(
        lambda r, x: np.sqrt(b(x)) / (2 * chi),
        (0, max(radii)),
        [s],
        method="DOP853",
        rtol=3.0e-14,
        atol=1.0e-15,
        t_eval=radii,
    ).y[0]
    out = {}
    for r, x in zip(radii, X):
        D = (x - s) ** 2 * (x + 1 + 2 * s) / x
        w = om(s) - om(x)
        g = np.diag([4 * chi**2 * (-D / b(x) + b(x) * w * w) / r**2, 0, x / s, x / s, b(x) / b(s)])
        g[0, 4] = g[4, 0] = 2 * chi * b(x) * w / (r * np.sqrt(b(s)))
        g[0, 1] = g[1, 0] = 1
        out[r] = g
    return out


def circularity(data, G, H):
    # Frobenius obstruction d(G^{-1}g_{orbit,base}) in a normalized frame.
    g, dg, _ = data
    k, b = [0, 3, 4], [1, 2]
    I = np.linalg.inv(G[0])
    A = I @ g[:, k, :][:, :, b]
    dA = I[:, None] @ (dg[:, :, k, :][:, :, :, b] - G[1] @ A[:, None])
    cur = dA[:, 0, :, 1] - dA[:, 1, :, 0]
    # Normalize the orbit vector in the orthogonal time and Cholesky spatial basis.
    shift = np.linalg.solve(G[0][:, 1:, 1:], G[0][:, 1:, :1])[..., 0]
    lapse2 = (G[0][:, 1:, 0] * shift).sum(-1) - G[0][:, 0, 0]
    t = np.sqrt(lapse2) * cur[:, 0]
    a = cur[:, 1:] + shift * cur[:, :1]
    m = np.linalg.cholesky(G[0][:, 1:, 1:])
    v = np.einsum("pji,pj->pi", m, a)
    return np.max(np.sqrt((t**2 + (v * v).sum(-1)) / np.linalg.det(H[0])))


def independent(tau, x, w, rho, n, N, a):
    data = wall(tau, x, rho, n, N, a)
    G, H = quotient(*data)
    E1, E2 = normalized(G[0], H[0], *gram_equations(*G, *H))
    R = max(np.max(abs(E1)), np.max(abs(E2)))
    spin = np.einsum("i,ij->j", w, spin_density(G[0], G[1], H[0]))
    name, path = CASES[tau]
    ref = 2 * load(name, SPECTRUM / path)["j_left"]
    return R, circularity(data, G, H), max(abs(spin[0] / ref - 1), abs(spin[1] / ref))


def run():
    radii = [0.01, 0.1, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0, 3.0]
    kr = kerr(radii)
    x, w = roots_legendre(58)
    saved = []
    for tau in (0, -6, 4):
        for n, N, a in ((48, 22, 1.0), (64, 28, 1.25), (80, 36, 1.35)):
            obj = Recurrence(tau, n, scale=a).extend(N)
            rows = evaluate(obj, x, radii, (N - 4, N))
            print("tau", tau, n, N, a, flush=True)
            for r in radii:
                y, R = rows[r, N]
                err = np.max(abs(y - rows[r, N - 4][0]))
                kerr_error = np.max(abs(y - kr[r])) if tau == 0 else ""
                stats = independent(tau, x, w, r, n, N, a)
                res = np.max(abs(R))
                saved.append([tau, n, N, a, r, res, *stats, err, kerr_error])
                if r in (0.1, 0.5, 1.0, 1.5, 3.0):
                    print(
                        "%4g  Einstein %.2e  gram %.2e  curl %.2e  spin %.2e  change %.2e"
                        % (r, res, *stats, err),
                        flush=True,
                    )
                if r <= 0.1:
                    assert max(res, *stats) < 1e-8
                if n == 80 and r <= 1:
                    assert max(res, *stats) < 1e-5
                    if tau == 0:
                        assert kerr_error < 1.0e-8
    with (HERE / "shoot_check.csv").open("w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            [
                "tau",
                "angular",
                "radial",
                "a",
                "rho",
                "max_E",
                "max_gram",
                "max_curl",
                "spin_relative",
                "metric_change_last_four",
                "Kerr_metric_error",
            ]
        )
        out.writerows(saved)


if __name__ == "__main__":
    run()
