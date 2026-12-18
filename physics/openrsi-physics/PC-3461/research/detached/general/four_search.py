"""Continue the fixed-K critical points of F1. Floating point, see four_search.md."""

import argparse
import ctypes
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from numpy.linalg import norm, lstsq, svd
from scipy.linalg import qr
from scipy.optimize import brentq, root

folder = Path(__file__).resolve().parent
active = [0, 1, 2, 3, 5]


def build():
    with TemporaryDirectory() as tmp:
        target = Path(tmp) / "survey.so"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-fPIC",
                "-shared",
                folder / "four_search.cpp",
                "-o",
                target,
            ],
            check=True,
        )
        lib = ctypes.CDLL(str(target))
        ptr = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
        lib.divided.argtypes = ptr, ptr
        lib.divided.restype = ctypes.c_int
        return lib


def state(x):
    z = np.empty((2, 7, 5))
    n = lib.divided(np.ascontiguousarray(x), z)
    if n < 0 or not np.isfinite(z).all():
        raise ValueError
    v = np.zeros((2, 7, 7))
    v[:, :, 0] = z[:, :, 0]
    v[0, :, 1:3] = z[0, :, 1:3]
    v[1, :, 3:5] = z[1, :, 1:3]
    v[:, :, 5:] = z[:, :, 3:]
    L, R = v
    ql, qr = L[5, 0], R[5, 0]
    if min(ql, qr) <= 0:
        raise ValueError
    h = ql / (ql + qr)
    dh = h * (1 - h) * (L[5, 1:] / ql - R[5, 1:] / qr)
    ell = (1 - h) * L[6, 0] + h * R[6, 0]
    dl = (1 - h) * L[6, 1:] + h * R[6, 1:] + (R[6, 0] - L[6, 0]) * dh
    m, q = (2 - 1 / ell) / 6, (1 - 2 * h) / (2 * ell)
    if m <= abs(q) or ell <= 0.5:
        raise ValueError
    dm, dq = dl / (6 * ell**2), (-dh - q * dl) / ell
    grad = (
        dm / m
        + 2 * (m * dm - q * dq) / (m * m - q * q)
        - 2 * dm / (1 - 2 * m)
        - 2 * ((1 - m) * dm + q * dq) / ((1 - m) ** 2 - q * q)
    )
    df = 2 / 3 * ((2 * h - 1) * dh / (h * (1 - h)) - np.sqrt(2) * grad)
    df[4] += 2 / 3
    eq = L[:5] - np.array([[1], [-1], [-1], [1], [-1]]) * R[:5]
    amp = []
    for i in [0, 2]:
        g, p = np.exp(x[i : i + 2])
        D = np.exp(x[4]) / (2 * g * p)
        a = np.zeros(7)
        a[0] = D - 2 * (1 - g) * (p - g)
        a[i + 1 : i + 3] = [-D + 2 * g * (p - 2 * g + 1), -D - 2 * p * (1 - g)]
        a[5] = D
        amp.append(a)

    # Match divided directions, then match signed physical amplitudes.
    def unit(A, a):
        B = norm(A[:, 0])
        d = A[:, 0] @ A[:, 1:] / B
        u = A[:, 0] / B
        value = B * a.copy()
        value[1:] += a[0] * d
        return u, (A[:, 1:] - u[:, None] * d) / B, value

    u, du, a = unit(L[3:5], amp[0])
    w, dw, b = unit(R[3:5] * np.array([[1], [-1]]), amp[1])
    sign = (-1) ** (order + 1)
    if sign * (u @ w) < 0.5:
        raise ValueError
    eq[3, 0] = u[0] * w[1] - u[1] * w[0]
    eq[3, 1:] = du[0] * w[1] + u[0] * dw[1] - du[1] * w[0] - u[1] * dw[0]
    eq[4] = a - sign * b
    E, J = eq[:, 0], eq[:, 1:]
    # t is the unit tangent at fixed K, d its orthogonal complement
    # in the surface normalized by d(log K)=1.
    U, s, V = svd(J[:, active])
    t, d = np.zeros((2, 6))
    t[active] = V[4]
    d[4] = 1
    d[active] = -V[:4].T @ ((U[:, :4].T @ J[:, 4]) / s[:4])
    return E, J, t, d, df, np.array([df @ t, df @ d, h, amp[0][0], s[3], n, norm(E)])


def oriented(x, ref=None):
    E, J, t, d, df, z = state(x)
    if ref is not None and ref @ t < 0:
        t = -t
        z[0] *= -1
    return E, J, t, d, z


def refine(center, ref):
    x = center.copy()
    for _ in range(12):
        E, J, t, d, z = oriented(x, ref)
        mat = np.vstack((J[:, active], ref[active]))
        step = lstsq(mat, np.r_[E, ref @ (x - center)], rcond=None)[0]
        if norm(step) < 5e-11 and norm(E) < 1e-9:
            return x, t, z
        if norm(step) > 0.3:
            raise ValueError
        x[active] -= step
    raise ValueError


def seed_at(x, K):
    for _ in range(400):
        a = np.log(K) - x[4]
        if abs(a) < 1e-10:
            return x
        t, d = state(x)[2:4]
        step = np.sign(a) * min(abs(a), 0.1, 0.28 / norm(d))
        for _ in range(16):
            try:
                y, b, _ = refine(x + d * step, t)
                if b @ t > 0.9:
                    break
            except ValueError:
                pass
            step *= 0.5
        else:
            raise ValueError("failed to reach level")
        x = y
    raise ValueError("level step budget")


def loop(seed, h):
    x, t, z = refine(seed, state(seed)[2])
    out = []
    step = h
    for _ in range(60000):
        try:
            y, b, w = refine(x + t * step, t)
            if b @ t < 0.95:
                raise ValueError
        except ValueError:
            step *= 0.5
            if step < 1e-5:
                raise ValueError("fixed-K step")
            continue
        out.append((x, t, z))
        if len(out) > 8 and norm(y - out[0][0]) < step * 1.2 and b @ out[0][1] > 0.95:
            return out
        x, t, z = y, b, w
        step = min(h, step * 1.35)
    raise ValueError("loop step budget")


def extrema(path):
    points = []
    for (x, t, z), (y, b, w) in zip(path, path[1:] + path[:1]):
        if z[0] * w[0] > 0:
            continue

        def section(q):
            return refine((1 - q) * x + q * y, t)

        q = brentq(lambda q: section(q)[2][0], 0, 1, xtol=1e-8)
        p, s, f = section(q)
        c = branch(p, s)[3]
        points.append(np.r_[p, c, f])
    return np.array(sorted(points, key=lambda a: -a[9]))


def branch(x, ref=None):
    E, J, t, d, z = oriented(x, ref)
    p = d / norm(d)
    # Differentiate the oriented slice gradient in two orthogonal directions.
    h = 1e-5

    def deriv(b):
        return (oriented(x + h * b, t)[4][0] - oriented(x - h * b, t)[4][0]) / (2 * h)

    curv, eta = deriv(t), deriv(p)
    size = np.hypot(curv, eta)
    s = (curv * p - eta * t) / size
    w = (curv * t + eta * p) / size
    return s, t, w, curv, size, p, z, E, J


def project(y, anchor, ref):
    x = y.copy()
    for _ in range(12):
        s, t, w, c, d, p, z, E, J = branch(x, ref)
        if norm(E) < 2e-9 and abs(z[0]) < 1e-7 and abs(anchor @ (x - y)) < 1e-8:
            return x, s, t, c, z
        dz = lstsq(np.vstack([J, t, p]), np.r_[E, 0.0, 0.0], rcond=None)[0]
        if norm(dz) > 0.4:
            raise ValueError
        x = x - dz
        dz = w * z[0] / d
        if abs(anchor @ s) < 0.85:
            raise ValueError
        dz += s * (anchor @ (x - y - dz)) / (anchor @ s)
        if norm(dz) > 0.4:
            raise ValueError
        x -= dz
    raise ValueError


def trace(x, h, floor):
    s, t, w, c, _, _, z, *_ = branch(x)
    if s[4] < 0:
        s = -s
    step = h
    out = []
    for _ in range(5000):
        out.append((x, s, t, c, z))
        if np.exp(x[4]) < floor:
            return out
        # Resolve the short interval near the homogeneous seed.
        # The K projection can become singular at the peak.
        if np.exp(x[4]) > 0.043 and order == 5:
            step = min(
                step,
                max(0.0006, 0.25 * np.sqrt(max(0.04352436524 - np.exp(x[4]), 0) * 500)),
            )
        while True:
            try:
                y, q, u, b, d = project(x + step * s, s, t)
                if abs(s @ q) < 0.96 or t @ u < 0.96:
                    raise ValueError
                break
            except ValueError:
                step *= 0.5
                if step < 1e-5:
                    raise ValueError("critical curve step")
        if q @ s < 0:
            q = -q
        x, s, t, c, z = y, q, u, b, d
        step = min(h, step * 1.4)
    raise ValueError("curve step budget")


def events(q):
    for i, (x, s, t, c, z) in enumerate(q[:-1]):
        y, rdir, _, b, d = q[i + 1]
        for name, a, v, index in [("fold", c, b, 3), ("stationary", z[1], d[1], 4)]:
            if a * v >= 0:
                continue

            if name == "stationary" and s[4] * rdir[4] < 0:
                print(" radial sign reversal across K turn, unresolved")
                continue

            def f(r):
                u = project((1 - r) * x + r * y, s, t)
                return u[3] if index == 3 else u[4][1]

            try:
                r = brentq(f, 0, 1, xtol=1e-7)
                row = project((1 - r) * x + r * y, s, t)
            except ValueError:
                print(f" unresolved {name} candidate near K={np.exp(x[4]):.10g}")
                continue
            if name == "stationary" and abs(row[4][1]) > 1e-5:
                name = "K projection pole"
            yield name, np.r_[row[0], row[3], row[4]]


def polish_fold(x):
    # Use four independent matching rows to refine E=0, F_T=0, F_TT=0.
    _, J, ref, *_ = oriented(x)
    ix = qr(J.T, pivoting=True)[2][:4]

    def residual(y):
        E, _, t, _, z = oriented(y, ref)

        def diff(r):
            return oriented(y + r * t, t)[4][0] - oriented(y - r * t, t)[4][0]

        h = 4e-4
        c = (45 * diff(h) - 9 * diff(2 * h) + diff(3 * h)) / (60 * h)
        return np.r_[E[ix], z[0], c]

    def jac(y):
        d = 1e-5
        return np.array(
            [(residual(y + d * u) - residual(y - d * u)) / (2 * d) for u in np.eye(6)]
        ).T

    y = root(residual, x, jac=jac, tol=1e-13).x
    z = oriented(y)[4]
    err = norm(residual(y))
    if err > 1e-7 or z[-1] > 1e-9 or z[5] != 4 or norm(x - y) > 0.1:
        raise ValueError("fold refinement")
    raw = np.r_[np.exp(y[:5]), y[5]]
    print("raw [gL,pL,gR,pR,K,T]", np.array2string(raw, precision=14))
    print(f"h={z[2]:.10g} logK slope={z[1]:.9g} residual={err:.2e}")
    return y


def mergers(step):
    seed = np.loadtxt(folder / "tilt_search.txt")[2, 1:7]
    for K in (0.0005, 0.005):
        seed = seed_at(seed, K)
        points = extrema(loop(seed, step))
        maxima = points[(points[:, 6] < 0) & (points[:, 9] > 0.5)]
        x = min(maxima, key=lambda r: r[9])[:6]
        s, t, *_ = branch(x)
        if s[4] < 0:
            s = -s
        for _ in range(120):
            y, v, u, c, z = project(x + 0.035 * s, s, t)
            if c > 0:
                a = polish_fold(x)
                b = polish_fold(a[[2, 3, 0, 1, 4, 5]])
                if norm(a[:5] - b[[2, 3, 0, 1, 4]]) > 1e-6:
                    raise ValueError("reflected fold")
                break
            if s @ v < 0:
                v = -v
            x, s, t = y, v, u
        else:
            raise ValueError("merger step budget")


def survey(step, floor, small):
    seeds = np.loadtxt(folder / "tilt_search.txt")
    seed = seeds[order - 2, 1:7]
    levels = [1e-5, 1e-4, 5e-4, 1e-3, 0.002, 0.005, 0.01, 0.02, 0.03, 0.04, 0.043]
    if small:
        levels = [1e-6, 1e-7, 1e-8]
    center = None
    for K in levels:
        seed = seed_at(seed, K)
        path = loop(seed, step)
        if any(z[5] != order for x, t, z in path):
            raise ValueError("order")
        points = extrema(path)
        maxima = points[points[:, 6] < 0]
        print(
            f"n={order} K={K:g} samples={len(path)} maxima={len(maxima)} minima={len(points) - len(maxima)} largest maximum slope={max(maxima[:, 8]):.5f}",
            flush=True,
        )
        if K == levels[0]:
            center = points
    if small:
        return
    for j, row in enumerate(center):
        if row[9] < 0.5 - 1e-6 or (row[6] > 0 and row[9] > 0.6):
            continue
        if row[9] < 0.6 and order == 4 and row[10] < 0:
            continue
        q = trace(row[:6], step, floor)
        a = np.array([np.r_[x, c, z] for x, s, t, c, z in q])
        if any(a[:, 12] != order):
            raise ValueError("curve order")
        slopes = a[a[:, 6] < 0, 8]
        extrema_summary = "none" if not len(slopes) else f"{max(slopes):.6g}"
        print(
            f"path={j} samples={len(q)} peak K={max(np.exp(a[:, 4])):.9g} largest maximum slope={extrema_summary} max residual={max(a[:, 13]):.2e}",
            flush=True,
        )
        for name, r in events(q):
            print(
                f" {name} K={np.exp(r[4]):.11g} h={r[9]:.11g} curvature={r[6]:.5g} logK slope={r[8]:.6g}",
                flush=True,
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=[4, 5])
    parser.add_argument("--step", type=float, default=0.10)
    parser.add_argument("--floor", type=float, default=1e-6)
    parser.add_argument(
        "--small",
        action="store_true",
        help="small K slices only, no continuation of extrema",
    )
    parser.add_argument(
        "--mergers",
        action="store_true",
        help="refine the two order-four folds in both orientations",
    )
    args = parser.parse_args()
    order = args.order
    lib = build()
    if args.mergers:
        if order != 4 or args.small:
            parser.error("--mergers needs order 4 without --small")
        mergers(args.step)
    else:
        survey(args.step, args.floor, args.small)
