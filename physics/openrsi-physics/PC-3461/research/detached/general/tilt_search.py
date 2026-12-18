"""Numerical search for maxima of F_1 over the stored census.

No numerical step is used in the interval proof. Use --survey to select
seeds afresh. The default checks the four asymmetric saddle seeds only.
"""

import argparse
import numpy as np
from scipy.optimize import root
from scipy.linalg import qr
from scipy.spatial import cKDTree
import hessian_census as old


def proj(x):
    E, J, f, df, meta, dj = old.proj(x)
    h = meta[1]
    z = h * (1 - h)
    return E, J, f - (2 / 3) * np.log(z), df + (2 / 3) * (2 * h - 1) * dj[1] / z, meta


def seed_rows(all_rows):
    seeds = {115, 2666, 558, 580}
    rec = []
    for i, n, sign, x in old.rows():
        if not all_rows:
            if i > max(seeds):
                break
            if i not in seeds:
                continue
        # Match the travel-time coordinate to the stored root.
        for j in range(4):
            E, J, *_ = proj(x)
            t = J[:, 5]
            step = E @ t / (t @ t)
            if abs(step) < 1e-12:
                break
            x[5] -= step
        E, J, f, df, _ = proj(x)
        T = old.tangent(J)
        rec.append((i, n, sign, x, f, T @ (T.T @ df), np.linalg.norm(E)))
    if not all_rows:
        return rec
    X = np.array([r[3] for r in rec])
    F = np.array([r[4] for r in rec])
    grad = np.array([r[5] for r in rec])
    print("matches, max shooting error", len(rec), max(r[6] for r in rec), flush=True)
    # Use independent seed choices to capture isolated and broad extrema.
    near = cKDTree(X).query(X, k=22)[1]
    sizes = np.linalg.norm(grad, axis=1)
    small = sizes == np.min(sizes[near], axis=1)
    high = F == np.max(F[near], axis=1)
    # Identify concave patches by fitting an approximate Hessian to nearby
    # projected gradients on the leading two singular directions.
    U, s, V = np.linalg.svd(X[near] - X[:, None, :], full_matrices=False)
    T = V[:, :2].transpose(0, 2, 1)
    g = (grad[:, None, :] @ T)[:, 0, :]
    dg = (grad[near] - grad[:, None, :]) @ T
    J = U[:, :, :2].transpose(0, 2, 1) @ dg / s[:, :2, None]
    H = (J + J.transpose(0, 2, 1)) / 2
    d = np.linalg.norm((np.linalg.inv(H) @ g[:, :, None])[:, :, 0], axis=1)
    peak = (np.linalg.eigvalsh(H)[:, 1] < 0) & (d < s[:, 0])
    picked = np.where(small | high | peak)[0]
    print(
        "small gradient, high score, concave fit, union",
        sum(small),
        sum(high),
        sum(peak),
        len(picked),
        flush=True,
    )
    return [rec[i] for i in picked]


def refine(x0):
    E, J, *_ = proj(x0)
    ids = qr(J.T, pivoting=True)[2][:4]
    Q = qr(J[ids].T)[0][:, 4:]

    def fun(x):
        E, J, _, df, _ = proj(x)
        N = qr(J[ids].T)[0][:, 4:]
        return np.r_[E[ids], Q.T @ N @ (N.T @ df)]

    x = root(fun, x0, tol=1e-10, options={"eps": 1e-15}).x
    E, J, f, df, meta = proj(x)
    T = old.tangent(J)
    residual = max(np.linalg.norm(E), np.linalg.norm(T.T @ df))
    g, p, gr, pr, K = np.exp(x[:5])
    amp = K / (2 * g * p) - 2 * (1 - g) * (p - g)
    if not (residual < 1e-9 and abs(amp) > 1e-5 and np.linalg.norm(x - x0) < 3):
        raise ArithmeticError
    d = 1e-6
    jac = np.array([(fun(x + d * v) - fun(x - d * v)) / (2 * d) for v in T.T]).T
    m = np.linalg.solve(Q.T @ T, jac[4:])
    eigen = np.linalg.eigvalsh((m + m.T) / 2)
    return x, meta, eigen, residual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--survey", action="store_true")
    args = parser.parse_args()
    accepted = 0
    solutions = []
    for i, n, sign, x0, *_ in seed_rows(args.survey):
        try:
            x, meta, eigen, res = refine(x0)
        except (ValueError, np.linalg.LinAlgError, ArithmeticError):
            continue
        accepted += 1
        if any(np.linalg.norm(x - y) < 1e-5 for y in solutions):
            continue
        solutions.append(x)
        print(
            f"row {i:5}, n≈{meta[2]:g}, K={np.exp(x[4]):.11g}, h={meta[1]:.11g}, eigenvalues {eigen}, residual {res:.2g}"
        )
    print("accepted, distinct", accepted, len(solutions))


if __name__ == "__main__":
    main()
