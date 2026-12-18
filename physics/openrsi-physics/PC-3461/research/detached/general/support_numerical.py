"""Direct quadrature versus independent cut derivatives. Floating point only."""

import csv
import gzip
import numpy as np

from variation_numerical import CENSUS, compare, half


def moments(g, p, gr, pr, K, radius):
    # Unit slope at the right end. Independent variable is proper distance.
    sol = half(gr, pr, K, -radius)
    s, w = np.polynomial.legendre.leggauss(12)
    lower, upper = sol.t[:-1], sol.t[1:]
    width = (upper - lower) / 2
    t = (upper + lower) / 2 + s[:, None] * width
    vals = sol.sol(t.ravel()).reshape(26, *t.shape)
    q, _, U, h, u, v = vals[:6]
    dq, _, dU, dh = vals[6:10]
    x, dx = vals[-2:]
    # Chain rule to hold x fixed. Initial omitted cell is analytic.
    jac = (
        w[:, None] * width * np.exp(U / 2 + h) * (q * (dU / 2 + dh) - (u / 2 + v) * dx)
    )
    x0 = sol.y[-2, 0]
    m0 = gr * x0 + jac.sum()
    m1 = gr * x0**2 / 2 + (x * jac).sum()

    f = sol.y[:, -1]
    q, R, _, _, _, v, dq, dR, _, _, _, dv = f[:12]
    ell, direct_B = f[-2:]
    k = -R
    B = 6 * (ell * m0 - m1) / k
    A = -6 * m0 - (6 * g - 2) * B
    C = -3 * (dq * v + q * dv)
    pred = np.array([2 * B - 4 * A + C, 2 * B - A - 2 * C, 2 * B + 2 * A + C]) / 3
    residual = np.array([A + dR, B - direct_B])
    return pred, residual


def main():
    with gzip.open(CENSUS, "rt") as f:
        rows = list(csv.DictReader(f))
    worst = np.zeros((2, 2))
    for n in range(6):
        for sign in (1, -1):
            row = next(
                r
                for r in rows
                if int(r["n"]) == n
                and int(r["initial_sign"]) == sign
                and float(r["K"]) == 0.024
                and float(r["g"]) == 0.21
            )
            args = [float(row[key]) for key in ("g", "p", "g_right", "p_right", "K")]
            _, _, (dh, du, _, dt) = compare(*args)
            cut = 2 * np.sqrt(3) * np.array([dt + 2 * du, dt + du - dh / 2, dt])
            scale = np.linalg.norm(cut)
            for i, r in enumerate((1000, 10000)):
                predicted, residual = moments(*args, r)
                worst[i] = np.maximum(
                    worst[i],
                    [
                        np.linalg.norm(residual) / scale,
                        np.linalg.norm(predicted - cut) / scale,
                    ],
                )
    print("Worst residuals relative to norm of jet normal, (A,B) then normal")
    for r, result in zip((1000, 10000), worst):
        print(r, *result)
    assert np.all(worst[1] < worst[0] / 4) and max(worst[1]) < 0.003


if __name__ == "__main__":
    main()
