"""Analytically continue two certified odd maxima to homogeneous Kerr.

Use with verify_odd_peaks.py, python-flint 0.6.0 and assertions enabled.
See ODD_PEAKS.md for the interpolation proof.
"""

from verify_odd_peaks import (
    B,
    Mat,
    series,
    seed,
    centre,
    ctx,
    col,
    eye,
    chart,
    tails,
    peak,
)
from flint import acb
from pathlib import Path
import sys


def disk(r):
    a = B(0, r)
    return acb(a, a)


def bound(x, N, steps):
    g, u, a, e = x
    state = g, u, acb(0), a, acb(1), -3 * a / 10
    for i, s in enumerate(steps):
        b = B(s) / sum(steps)
        T = chart(state, e, b, N, i == 0)
        D = tails(T, e, b, N, i == 0)
        G, Q, W, Y = T

        def deriv(F):
            return sum(j * c for j, c in enumerate(F)) / b

        state = sum(G), deriv(G), sum(Q), deriv(Q), sum(W), sum(Y)
        state = [z + disk(d) for z, d in zip(state, D)]
    g, u, q, a, w, y = state
    assert all(z.is_finite() for z in state)
    return max(a.abs_upper(), u.abs_upper(), w.abs_upper())


def cheb(n):
    angles = [B.pi() * (2 * i + 1) / (2 * n) for i in range(n)]
    return [ang.cos() for ang in angles], Mat(
        [[(k * ang).cos() * (2 if k else 1) / n for ang in angles] for k in range(n)]
    )


def block(E):
    return Mat([[z.d[j, 0] for j in range(3)] for z in E])


def limit(n):
    return {1: -B(3) / 2, 3: -B(15) / 4}[n]


def predictor(n, L):
    nodes, A = cheb(L)
    out = []
    for t in nodes:
        z = (1 + t) / 2
        x = [u + z * (v - u) for u, v in zip(seed(n)[:3], centre(n))]
        e = z * limit(n)
        for m in [30, 32, 38, 58, 69]:
            E, _, _ = series(x + [e], m, [3, 1] if n == 1 else [2, 1, 1])
            x = (col(x) - block(E).solve(col([j.v for j in E]))).mid().entries()
        out.append(x)
    co = A * Mat(out)
    for i in range(L):
        print(" ".join(co[i, j].str(42, radius=False) for j in range(3)), flush=True)


def poly(A, t):
    values = []
    for j in range(3):
        hi = prev = 0
        for k in range(len(A) - 1, 0, -1):
            hi, prev = A[k][j] + 2 * t * hi - prev, hi
        values.append(A[0][j] + t * hi - prev)
    return values


def mnorm(A):
    return max(
        sum(A[i, j].abs_upper() for j in range(A.ncols())).abs_upper()
        for i in range(A.nrows())
    )


def slab(n, A, i, count, p, r):
    N, steps = (59, [3, 1]) if n == 1 else (74, [2, 1, 1])
    t = -1 + B(2 * i + 1) / count

    def data(t):
        return poly(A, t) + [limit(n) * (1 + t) / 2]

    R = B(4)
    h = B("0.0005")
    X = data(t + disk(R / count))
    M = bound([v + disk(h) for v in X[:3]] + [X[3]], 42, steps)
    nodes, L = cheb(p)
    residual = []
    deriv = []
    for z in nodes:
        x = data(t + z / count)
        E, _, _ = series(x, N, steps, True)
        residual.append([j.v for j in E])
        deriv.append(block(E).entries())
    co = L * Mat(deriv)
    vals = L * Mat(residual)
    C = Mat(3, 3, [co[0, j] for j in range(9)]).mid().inv()
    assert abs(C.det()) > 0
    # Chebyshev nodal product and Cauchy derivative bounds on the disk.
    interp = M * 2 / (2 * (R - 1)) ** p
    eta = (
        mnorm(C)
        * (
            max(
                sum(vals[k, j].abs_upper() for k in range(p)).abs_upper()
                for j in range(3)
            )
            + interp
        )
        / r
    )
    D = Mat(
        3,
        3,
        [
            co[0, j]
            + B(
                0,
                sum(co[k, j].abs_upper() for k in range(1, p))
                + interp / h
                + 6 * M * r / (h - r) ** 2,
            )
            for j in range(9)
        ],
    )
    test = eta + mnorm(eye(3) - C * D)
    assert test < 1, (n, i, test)
    return test.abs_upper()


def inputs(n):
    path = Path(__file__).with_name(f"odd_path_{n}.txt")
    A = [[B(v).mid() for v in s.split()] for s in path.read_text().splitlines()]
    assert A and all(len(row) == 3 for row in A)
    return A


def check(n):
    ctx.prec = 448
    X = peak(n)
    ctx.prec = 180
    A = inputs(n)
    count, p, r = (8, 26, B("1e-14")) if n == 1 else (36, 31, B("1e-15"))
    for x in [X, seed(n)]:
        t = 2 * x[3] / limit(n) - 1
        assert -1 <= t <= 1
        assert all(abs(u - v) < r for u, v in zip(poly(A, t), x[:3]))
    for i in range(64):
        t = -1 + B(2 * i + 1, 1) / 64
        e = limit(n) * (1 + t) / 2
        g, u, a = [z + B(0, r) for z in poly(A, t)]
        P = a * u + 2 * g * (1 - g)
        K = 2 * g * P * (-3 * a * a * a * e / 10 + 2 * (1 - g) * (P - g))
        assert g > 0 and a > 0 and P > 0 and K > B("0.03")
    worst = max(slab(n, A, i, count, p, r) for i in range(count))
    print(n, count, "pieces,", count * p, "nodes, worst test", worst.str(6), flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--generate":
        predictor(int(sys.argv[2]), 16)
    else:
        for order in map(int, sys.argv[1:]) if len(sys.argv) > 1 else (1, 3):
            check(order)
