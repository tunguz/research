"""Exploratory search for stationary points of the same-slope comparison."""

import csv, gzip, ctypes, os, math
from pathlib import Path
import numpy as np
from scipy.optimize import root
from scipy.linalg import qr
import argparse
import tempfile
import subprocess


def compile_library():
    source = Path(__file__).resolve().with_suffix(".cpp")
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp) / "hessian.so"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-fPIC",
                "-shared",
                str(source),
                "-o",
                str(target),
            ],
            check=True,
        )
        return ctypes.CDLL(str(target))


lib = (
    ctypes.CDLL(os.environ["HESSIAN_LIB"])
    if "HESSIAN_LIB" in os.environ
    else compile_library()
)
ptr = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
lib.halves.argtypes = (ptr, ptr)
lib.halves.restype = ctypes.c_int
lib.travel.argtypes = (ctypes.c_double,) * 3
lib.travel.restype = ctypes.c_double

data = Path(__file__).resolve().parents[2] / "census_roots.csv.gz"
gamma = math.sqrt(2)


def proj(x):
    z = np.empty((2, 7, 5))
    n = lib.halves(np.ascontiguousarray(x), z)
    if n < 0:
        raise ValueError
    raw = np.zeros((2, 7, 7))
    raw[:, :, 0] = z[:, :, 0]
    raw[0, :, 1:3] = z[0, :, 1:3]
    raw[1, :, 3:5] = z[1, :, 1:3]
    raw[:, :, 5:] = z[:, :, 3:]
    L, R = raw
    eq = L[:5] - np.array([[1], [-1], [-1], [1], [-1]]) * R[:5]
    ql, qr = L[5, 0], R[5, 0]
    dl, dr = L[5, 1:], R[5, 1:]
    if min(ql, qr) <= 0:
        raise ValueError
    h = ql / (ql + qr)
    dh = h * (1 - h) * (dl / ql - dr / qr)
    a, b = L[6, 0], R[6, 0]
    length = (1 - h) * a + h * b
    dlen = (1 - h) * L[6, 1:] + h * R[6, 1:] + (b - a) * dh
    m, q = (2 - 1 / length) / 6, (1 - 2 * h) / (2 * length)
    dm, dq = dlen / (6 * length**2), (-dh - q * dlen) / length
    if m <= abs(q) or length <= 0.5:
        raise ValueError
    ka = 8 * m * (m * m - q * q) * (1 - 2 * m) * ((1 - m) ** 2 - q * q)
    grad = (
        dm / m
        + 2 * (m * dm - q * dq) / (m * m - q * q)
        - 2 * dm / (1 - 2 * m)
        - 2 * ((1 - m) * dm + q * dq) / ((1 - m) ** 2 - q * q)
    )
    dt = np.array([0.0, 0.0, 0.0, 0.0, 1.0, 0.0])
    df = 2 / 3 * (dt - gamma * grad)
    f = 2 / 3 * (x[4] - gamma * np.log(ka))
    return eq[:, 0], eq[:, 1:], f, df, np.array([length, h, n]), np.array([dlen, dh])


def tangent(J):
    return np.linalg.svd(J)[2][-2:].T


def rows():
    with gzip.open(data, "rt") as stream:
        for i, r in enumerate(csv.DictReader(stream)):
            g, p, gr, pr, k = map(
                float, (r["g"], r["p"], r["g_right"], r["p_right"], r["K"])
            )
            x = np.log([g, p, gr, pr, k])
            yield i, int(r["n"]), int(r["initial_sign"]), np.r_[x, lib.travel(g, p, k)]


def evaluate(x):
    for j in range(4):
        E, J, f, df, meta, dj = proj(x)
        step = E @ J[:, 5] / (J[:, 5] @ J[:, 5])
        if abs(step) < 1e-12:
            break
        x[5] -= step
    E, J, f, df, meta, dj = proj(x)
    T = tangent(J)
    grad = df @ T
    norm = np.linalg.norm(grad)
    g, p, gr, pr, K = np.exp(x[:5])
    amp = K / (2 * g * p) - 2 * (1 - g) * (p - g)
    U = np.array([2, 1, 0, 0, 0, 0])
    V = np.array([0, 0, 2, 1, 0, 0])
    W = np.array([0, 0, 0, 0, 1, 0])
    length, h, n = meta
    err = np.linalg.norm(((1 - h) * U + h * V - 2 / 3 * (1 + length) * W) @ T)
    return np.r_[x, meta, f, max(abs(E)), err, amp, norm, np.max(abs(T.T @ dj.T))]


def refine(x0):
    # Select four locally independent constraints. The two-dimensional
    # derivative is projected onto a fixed reference frame for continuity.
    E, J, f, df, meta, dj = proj(x0)
    ids = qr(J.T, pivoting=True)[2][:4]
    Q = qr(J[ids].T)[0][:, 4:]

    def fun(x):
        E, J, f, df, meta, dj = proj(x)
        N = qr(J[ids].T)[0][:, 4:]
        return np.r_[E[ids], Q.T @ N @ (N.T @ df)]

    x = root(fun, x0, tol=1e-10, options={"eps": 1.0e-15}).x
    E, J, f, df, meta, dj = proj(x)
    T = tangent(J)
    residual = max(np.linalg.norm(E), np.linalg.norm(T.T @ df))
    if not residual < 1.0e-6:
        raise ArithmeticError("Nonconvergent local refinement")
    d = 1.0e-6
    jac = np.array([(fun(x + d * v) - fun(x - d * v)) / (2 * d) for v in T.T]).T
    m = np.linalg.solve(Q.T @ T, jac[4:])
    eigen = np.linalg.eigvalsh((m + m.T) / 2)
    return x, meta, eigen, residual


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--scan",
        type=Path,
        help="Also save diagnostic array over the full 33,912 sample file",
    )
    args = parser.parse_args()
    seeds = {112, 2462, 2738}
    z = []
    skipped = 0
    found = {}
    for i, n, sign, x in rows():
        if not args.scan:
            if i > max(seeds):
                break
            if i not in seeds:
                continue
        try:
            row = evaluate(x)
        except (ValueError, np.linalg.LinAlgError, ArithmeticError):
            skipped += 1
            continue
        z.append(np.r_[i, n, sign, row])
        if i in seeds:
            center, meta, eigen, res = refine(x)
            print(
                f"row {i} n={n} sign={sign}, K={np.exp(center[4]):.12g}, "
                f"length={meta[0]:.10g}, h={meta[1]:.10g}, "
                f"estimated Hessian eigenvalues={eigen}, residual={res:.3g}"
            )
            found[i] = center
    assert set(found) == seeds and np.max(abs(found[112] - found[2462])) < 1.0e-6
    if args.scan:
        np.save(args.scan, z)
        print("diagnostic rows", len(z), "skipped", skipped)
