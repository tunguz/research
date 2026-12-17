"""Floating-point exploration of the tail Gram criterion.

These computations use the census samples, not verified ODE enclosures.
Only use the cosine coordinate on profiles without a volume turn.
"""

import csv
import gzip
import numpy as np
from scipy.special import roots_legendre
from variation_numerical import CENSUS, half, cut


def examples():
    # Select the first monotone-volume example on K=.024 for each order.
    samples = {}

    def axis(g, p, K):
        return 6 * g + p / g + K / (g * p * p) - 4

    with gzip.open(CENSUS, "rt") as f:
        for row in csv.DictReader(f):
            if row["K"] != "0.024":
                continue
            n = int(row["n"])
            K, g, p, h, r = (
                float(row[c]) for c in ("K", "g", "p", "g_right", "p_right")
            )
            if n not in samples and axis(g, p, K) * axis(h, r, K) < 0:
                samples[n] = (K, g, p, h, r)
    return samples


def profile(K, g, p, h, r):
    left = half(g, p, K, -4.0)
    right = half(h, r, K, -4.0)
    total = left.t[-1] + half(h, r, K, 4.0).t[-1]
    err = total - (right.t[-1] + half(g, p, K, 4.0).t[-1])
    q, A, *_ = cut(left, total / 2, 1)
    qr, B, *_ = cut(right, total / 2, -1)
    k = q / qr
    err = max(abs(err), abs(A - B).max())
    alpha = np.pi / total

    def coeff(x):
        s = np.arccos(-x) / alpha
        rat = np.sqrt(1 - x**2)
        z = s <= total / 2
        pieces = np.empty((6, len(x)))
        pieces[:, z] = left.sol(s[z])[:6]
        pieces[:, ~z] = right.sol(total - s[~z])[:6]
        q, R, U, h, p, y = pieces
        r = R / q * np.where(z, 1, -1)
        y, p = y * np.where(z, 1, -1), p * np.where(z, 1, -1)
        assert np.all(p > 0) or np.all(p < 0)
        q = q * np.where(z, 1, k)
        G, L, J = np.exp(U / 2 + h), np.exp(-U / 2 - 3 * h), K * np.exp(-U / 2 + 3 * h)
        D = 6 * G + L + J - 4
        H = G + (J - L) / 2
        w = y / p
        dw = (-H - D * w) / p
        V = G + 1.5 * (L + J) + 6 * (H * w - y * dw)
        F = (V - (6 * G - 2 - r**2 / 2) / 4 - r**2 / 16) / alpha**2 - (
            1 + 1 / rat**2
        ) / 4
        M = dw / (alpha * rat * np.sqrt(q * alpha / rat))
        return F, M

    return coeff, err


def gram(coeff, order, N=14):
    x, W = roots_legendre(order)
    F, M = coeff(x)
    j = np.arange(N + 1)
    P = np.polynomial.legendre.legvander(x, N) * np.sqrt(j + 0.5)
    R = np.column_stack((P * F[:, None], -M))
    low = np.einsum("ki,kj,k->ij", P, R, W)
    A = np.vstack((np.diag(j * (1 + j)) - low[:, :-1], -low[:, -1]))
    residual = R - np.einsum("ij,jk->ik", P, low)
    S = np.einsum("ki,kj,k->ij", residual, residual, W)
    # Sample maximum only. A certificate would require a global upper bound.
    gap = (N + 1) * (N + 2) - F.max()
    Z = np.linalg.solve(S + np.eye(len(S)), A)
    H = gap**2 * np.einsum("ki,kj->ij", A, Z) - S[:-1, :-1]
    lam = np.linalg.eigvalsh((H + H.T) / 2)[0]
    assert np.isfinite([*F, *M, gap, lam]).all()
    return F.min(), F.max(), gap, lam


def main():
    print("Exploratory. Sample extrema and ordinary floating point only.")
    print("n g match_error F_min F_max gap min_eigenvalue(256,512,1024)")
    rows = examples()
    for n in range(6):
        coeff, err = profile(*rows[n])
        values = [gram(coeff, order) for order in (256, 512, 1024)]
        assert err < 1e-6
        print(
            n,
            rows[n][1],
            "%.2g" % err,
            *("%.5g" % t for t in values[-1][:3]),
            *("%.5g" % v[-1] for v in values)
        )


if __name__ == "__main__":
    main()
