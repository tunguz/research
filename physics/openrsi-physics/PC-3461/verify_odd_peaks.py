"""Two regular half-profiles joined at x=0. See ODD_PEAKS.md."""

from flint import arb as B, arb_mat as Mat, ctx
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.prec = 448


def col(x):
    return Mat([[v] for v in x])


def eye(n):
    return Mat([[int(i == j) for j in range(n)] for i in range(n)])


class Jet:
    """Value, gradient and Hessian with respect to the four left jets."""

    __slots__ = ("v", "d", "h")

    def __init__(self, v=0, d=None, h=None):
        self.v = B(v)
        self.d = Mat(4, 1) if d is None else d
        self.h = Mat(4, 4) if h is None else h

    def __add__(self, b):
        if type(b) is Jet:
            return Jet(self.v + b.v, self.d + b.d, self.h + b.h)
        return Jet(self.v + b, self.d, self.h)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.d, -self.h)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if type(b) is Jet:
            outer = self.d * b.d.transpose()
            return Jet(
                self.v * b.v,
                self.d * b.v + b.d * self.v,
                self.h * b.v + b.h * self.v + outer + outer.transpose(),
            )
        return Jet(self.v * b, self.d * b, self.h * b)

    __rmul__ = __mul__

    def __truediv__(self, b):
        return self * (B(1) / b)

    def inv(self):
        x = 1 / self.v
        return Jet(
            x,
            self.d * (-x * x),
            (self.d * self.d.transpose() * (2 * x) - self.h) * (x * x),
        )


def var(x):
    return [Jet(z, col([int(i == j) for i in range(4)])) for j, z in enumerate(x)]


def reciprocal(z):
    return z.inv() if isinstance(z, Jet) else 1 / z


def chart(state, e, b, N, axis):
    g, u, q, a, w, y = state
    G, Q, W, Y = [g, u * b], [q, a * b], [w], [y]
    # The singular first step solves for w one degree later.
    inv = -reciprocal(Q[int(axis)])
    for j in range(N + 1):
        c = b * b / ((j + 1) * (j + 2))
        G.append(e * Y[j] * c)
        Q.append((6 * G[j] - (2 if j == 0 else 0)) * c)
        if j == N:
            break
        Y.append(sum(G[k] * W[j - k] for k in range(j + 1)) * b / (j + 1))
        m = j + 1 + int(axis)
        prod = sum(Q[k] * W[m - k] * (m + 2 * k) for k in range(1 + int(axis), m + 1))
        W.append(inv * (10 * b * Y[j + int(axis)] + prod) / (m + 2 * int(axis)))
    for j in [N + 1, N + 2]:
        Q.append(G[j] * (6 * b * b / ((j + 1) * (j + 2))))
    return G, Q, W, Y


SIGMA = B(2) ** -16


def size(z):
    if not isinstance(z, Jet):
        return z.abs_upper()
    return (
        z.v.abs_upper()
        + SIGMA * sum(c.abs_upper() for c in z.d.entries())
        + SIGMA**2 / 2 * sum(c.abs_upper() for c in z.h.entries())
    ).abs_upper()


def with_error(z, err):
    return z + Jet(
        B(0, err),
        Mat(4, 1, [B(0, err / SIGMA)] * 4),
        Mat(4, 4, [B(0, 2 * err / SIGMA**2)] * 16),
    )


def tails(T, e, b, N, axis):
    """Simultaneous l1 tail supersolution. See ODD_PEAKS.md."""
    G, Q, W, Y = [[size(z) for z in S] for S in T]
    inv = size(reciprocal(T[1][int(axis)]))
    suffix = [B(0)] * (N + 2)
    for j in range(N, -1, -1):
        suffix[j] = W[j] + suffix[j + 1]

    def high(A, L):
        return sum(a * suffix[max(0, L - k)] for k, a in enumerate(A) if L - k <= N)

    p = N + 1 + 3 * int(axis)
    A = [
        q * (1 + B(2 * (k - int(axis))) / p) if k > int(axis) else B(0)
        for k, q in enumerate(Q)
    ]
    a0 = high(A, N + 1 + int(axis))
    y0 = high(G, N)
    end = B(0) if axis else Y[N]
    sx, sg, sa, sw = size(e), sum(G), sum(A), sum(W)
    assert inv * sa < 1, ("shorten step", inv * sa)
    dy = dw = B(0)
    for _ in range(300):
        dg1 = b * sx * dy / (N + 2)
        dg = b * dg1 / (N + 3)
        dq1 = 6 * b * dg / (N + 4)
        dq = b * dq1 / (N + 5)
        fy = b / (N + 1) * (y0 + sg * dw + dg * (sw + dw))
        fw = inv * (
            10 * b / p * (end + dy) + a0 + sa * dw + (dq + 2 * b * dq1 / p) * (sw + dw)
        )
        if fy < dy and fw < dw:
            return dg, dg1, dq, dq1, dw, dy
        dy = (fy * B("1.01")).abs_upper()
        dw = (fw * B("1.01")).abs_upper()
    raise ArithmeticError(("no tail", inv * sa, dy, dw))


def zeros(T, D, axis):
    """Count Y zeros, proving Q,G positive on the open step."""
    dg, _, dq, _, dw, dy = D
    G, Q, W, Y = [[z.v for z in S] for S in T]
    if axis:
        Q = Q[1:]

    def poly(F, error, z):
        value = F[-1]
        for c in reversed(F[:-1]):
            value = value * z + c
        return value + B(0, error)

    def sign(t):
        return 1 if t > 0 else -1 if t < 0 else 0

    def count(lo, hi, depth):
        mid = (lo + hi) / 2
        z = mid + B(0, (hi - lo) / 2)
        if poly(G, dg, z) > 0 and poly(Q, dq, z) > 0:
            if sign(poly(Y, dy, z)):
                return 0
            if sign(poly(W, dw, z)):
                i = sign(poly(Y, dy, lo))
                j = sign(poly(Y, dy, hi))
                if i * j:
                    return int(i != j)
        assert depth > 0
        return count(lo, mid, depth - 1) + count(mid, hi, depth - 1)

    return count(B(0), B(1), 24)


def series(x, N, steps, rigor=False, n=None):
    count = 0
    g, u, a, e = var(x)
    P = a * u + 2 * g * (1 - g)
    K = 2 * g * P * (-3 * a * a * a * e / 10 + 2 * (1 - g) * (P - g))
    state = g, u, Jet(0), a, Jet(1), -3 * a / 10
    for i, s in enumerate(steps):
        b = B(s) / sum(steps)
        G, Q, W, Y = chart(state, e, b, N, i == 0)

        def deriv(z):
            return sum(c * j for j, c in enumerate(z)) / b

        state = sum(G), deriv(G), sum(Q), deriv(Q), sum(W), sum(Y)
        if rigor:
            T = G, Q, W, Y
            D = tails(T, e, b, N, i == 0)
            if n is not None:
                count += zeros(T, D, i == 0)
            state = [with_error(z, d) for z, d in zip(state, D)]
    if n is not None:
        assert 2 * count - 1 == n
    g, u, q, a, w, y = state
    return [a, u, w], [q, g, e * y], K


def grads(jets):
    return Mat([[z.d[i, 0] for i in range(4)] for z in jets])


def split(D, j=3):
    ix = [k for k in range(4) if k != j]
    A = Mat([[D[i, k] for k in ix] for i in range(3)])
    V = A.solve(col([-D[i, j] for i in range(3)]))
    return A, ix, col([V[ix.index(k), 0] if k != j else 1 for k in range(4)])


def reduced(E, K):
    """F=(E, K\u2032 d) and its Jacobian. Here d spans ker DE and d[3]=1."""
    A, ix, d = split(grads(E))
    mu = A.transpose().solve(col([K.d[k, 0] for k in ix]))
    h = K.h
    for i, z in enumerate(E):
        h -= z.h * mu[i, 0]
    grad = h * d
    df = grads(E + [Jet(0, grad)])
    f = col([z.v for z in E] + [(K.d.transpose() * d)[0, 0]])
    return f, df, mu, h, d


def seed(n):
    b = B(10) / (3 * (n + 3) * (n + 4) - 8)
    return [(1 - b) / 3, B(0), 2 * b, B(0)]


def mesh(n):
    denominator = max(16, (n + 2) ** 2 // 2)
    x = 2
    # The first step shrinks with order. Later steps grow away from the axis.
    steps = [x]
    while x < denominator:
        steps.append(min(max(1, x // 3), denominator - x))
        x += steps[-1]
    return steps


def hom(n):
    m = seed(n)[0]
    return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


def settings(n):
    if n <= 17:
        return 80 + 4 * n, max(94, 46 + 6 * n)
    return 9 * n + 16, 37 + 6 * n


def generate(n):
    """Optional Newton search. Its output is untrusted."""
    N, _ = settings(n)
    x = seed(n)
    for m in [68] * 5 + [N] * 2:
        E, _, K = series(x, m, mesh(n))
        f, D, _, _, _ = reduced(E, K)
        x = (col(x) - D.solve(f)).mid().entries()
    print(n, *[z.str(90, radius=False) for z in x], flush=True)


def centre(n):
    path = Path(__file__).with_name("odd_peak_centres.txt")
    rows = [row.split() for row in path.read_text().splitlines() if row.strip()]
    (row,) = [row for row in rows if int(row[0]) == n]
    assert len(row) == 5
    return [B(t).mid() for t in row[1:]]


def peak(n):
    N, r = settings(n)
    x = centre(n)
    E, _, K = series(x, N, mesh(n), True)
    f, D, _, _, _ = reduced(E, K)
    C = D.mid().inv()
    assert abs(C.det()) > 0
    radius = B(2) ** (-r)
    eta = max(z.abs_upper() for z in (C * f).entries()) / radius
    X = [z + B(0, radius) for z in x]
    g, u, a, e = X
    assert 0 < g < 1 and a > 0 and e < 0 and a * u + 2 * g * (1 - g) > 0
    E, T, K = series(X, N, mesh(n), True, n)
    _, D, mu, h, d = reduced(E, K)
    A = eye(4) - C * D
    L = max(sum(A[i, j].abs_upper() for j in range(4)).abs_upper() for i in range(4))
    assert eta + L < 1, (n, eta, L)
    v = split(grads(T))[2]
    hh = (d.transpose() * h * d)[0, 0]
    vv = (v.transpose() * h * v)[0, 0] - 2 * mu[2, 0] * (v.transpose() * E[2].d)[
        0, 0
    ] / e
    assert hh < 0 and vv < 0
    assert hom(n) < K.v < hom(n + 1)
    assert K.v.rad() < B("1e-26")
    print(
        n,
        "K",
        K.v.str(22),
        "parallel",
        hh.str(5),
        "transverse",
        vv.str(5),
        "contraction test",
        (eta + L).str(5),
        flush=True,
    )
    return X


if __name__ == "__main__":
    args = sys.argv[1:]
    action = peak
    if args and args[0] == "--generate":
        action = generate
        args = args[1:]
    for order in map(int, args) if args else range(1, 26, 2):
        action(order)
