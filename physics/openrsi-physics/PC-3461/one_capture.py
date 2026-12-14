"""Order-one confinement through mean .0196. See ONE_CAPTURE.md."""

from math import isqrt
import one_disk as c
from fractions import Fraction as D
from math import factorial
from flint import arb, arb_mat, ctx
from functools import lru_cache
from one_disk import (
    frac,
    root,
    low,
    Q,
    A,
    X,
    ZERO,
    mean,
    solve_polynomial,
    m,
    b,
    q,
    rfrom,
)
from collections import defaultdict

if not __debug__:
    raise RuntimeError
ctx.prec = 180


def ballot(x):
    return arb(x.numerator) / x.denominator


def hyp(a, b):
    return root(a * a + b * b)


def operators():
    n = 36

    @lru_cache(None)
    def entry(i, j, k, idx):
        if i + j < k or j + k < i or i + k < j or (i + j + k) % 2:
            return arb(0)
        f, t, h, mul = c.tensor(i, j, k)
        if idx == 1 and i >= 3:
            mul *= D(5040 * factorial(i - 3), factorial(i + 3))
        return arb((f, t, h)[idx]) * ballot(mul).sqrt()

    for idx in (0, 1):
        z = arb
        n0 = n + 1
        d = n0 * (n0 + 1) - 6
        g = d - 14
        mult = (
            (arb(5040) * factorial(n0 - 3) / factorial(n0 + 3)).sqrt()
            if idx
            else arb(1)
        )

        def tail(a, s):
            return (
                mult
                * (
                    d * a
                    + 4 * arb(q) * z(d).sqrt() / z(3).sqrt()
                    + arb(b) * (d if idx else 14) * s
                )
                / g
            )

        for j in (-1, 0, 1, 4):
            mat = [
                [entry(i, j, k, idx) for k in range(3, n + j + 1) if k != 4]
                if j > 0
                else [entry(i, k, 4, idx) for k in range(2 + j, n + 5)]
                for i in range(2, n + 1)
            ]
            u = arb_mat(mat)
            y = u * u.transpose()
            for _ in range(6):
                y = y * y
            trace = sum(y[i, i] for i in range(y.nrows()))
            if j <= 0:
                k = (n - 3) * (n - 2)
                s = (z(9) / 2).sqrt()
                w = tail(2 * arb(q) * s / z(k * (k - 2)).sqrt(), s)
            else:
                s = z(2 * j + 1).sqrt()
                a = (
                    arb(q) / z(3).sqrt()
                    if j == 1
                    else 2 * arb(q) * s / z(360).sqrt() / z(2).sqrt()
                )
                w = tail(a, s)
                assert (
                    sum(entry(i, j, 4, idx) ** 2 for i in range(2, 9))
                    < arb({1: (".754", ".451"), 4: (".266", ".56")}[j][idx]) ** 2
                )
                assert (
                    sum(entry(4, j, k, 2) ** 2 for k in range(3, 9) if k != 4)
                    < arb(".34" if j == 1 else ".18") ** 2
                )
            goal = z(
                {
                    -1: ("1.08", "1.0"),
                    0: (".76", ".83"),
                    1: (".81", ".91"),
                    4: (".68", ".66"),
                }[j][idx]
            )
            assert w < goal and trace < (goal**2 - w**2) ** 64, (
                j,
                idx,
                w,
                goal,
                (trace.root(64) + w * w).sqrt(),
            )
    print("PASS sharper column bounds", flush=True)


def gen(n):
    E = defaultdict(lambda: ZERO)
    W = defaultdict(lambda: ZERO)
    W[0, 0] = X
    rr = defaultdict(lambda: ZERO)
    for i in range(1, n + 1):
        for j in range(i + 1):
            a = i - j
            if a > 0:
                dd = W[i - 1, j] + sum(
                    (
                        b * E[k, idx] * W[i - 1 - k, j - idx]
                        for k in range(1, i)
                        for idx in range(max(0, j - i + 1 + k), min(j, k) + 1)
                    ),
                    ZERO,
                )
                u = 105 * dd.integral().integral().integral()
                c = -Q(105, 14) * (
                    W[i - 1, j][1]
                    + sum(
                        rr[k, idx][0] * W[i - 1 - k, j - idx][1]
                        + 3 * rr[k, idx][1] * W[i - 1 - k, j - idx][0]
                        for k in range(1, i)
                        for idx in range(max(0, j - i + 1 + k), min(j, k) + 1)
                    )
                )
                u = u + X * X * c / 2
                u = u - mean(u) - 3 * X * mean(u * X)
                E[i, j] = u
                rr[i, j] = rfrom(u)
            elif i == 1:
                E[1, 1] = X
                rr[1, 1] = rfrom(X)
        for j in range(i + 1):
            src = sum(
                (
                    rr[k, idx] * W[i - k, j - idx].derivative().derivative()
                    + 4 * rr[k, idx].derivative() * W[i - k, j - idx].derivative()
                    + 28 * m * E[k, idx] * W[i - k, j - idx]
                    for k in range(1, i + 1)
                    for idx in range(max(0, j - i + k), min(j, k) + 1)
                ),
                ZERO,
            )
            w, t = solve_polynomial(-src, 1, 8, A**3, X)
            E[i, j] += t / 14
            rr[i, j] -= q * A * t / 14
            W[i, j] = w
    return E, W


def upper(x):
    return -D((-x * 10**12) // 1, 10**12)


def up(x):
    x = D(x)
    if not x:
        return x
    p = 10**45
    return D(isqrt(x.numerator * p * p // x.denominator) + 1, p)


def jetbounds(d):
    E, W = gen(d)
    v = [D(1)]

    y = [[D(0)] for _ in range(4)]
    wm = [up(D(9, 2))]

    for i in range(1, d + 1):
        for row in (v, wm, *y):
            row.append(D(0))
        for j in range(i + 1):
            e = E[i, j]
            w = W[i, j]
            t = D(3) ** (2 * i - j)

            nv = up(frac(mean(A**3 * w * w)) * t * D(315**2, 5040))
            v[i] += nv
            wm[i] += nv * (w.degree() + 4)
            for k, row in enumerate(y):
                if k:
                    e = e.derivative()
                ne = up(frac(mean(e * e * A**k)) * t)
                row[i] += ne

    return v, y, wm


def ev(a, t):
    return sum(v * t**i for i, v in enumerate(a))


def tail(a, b, t, d):
    return sum(
        ai * bj * t ** (i + j)
        for i, ai in enumerate(a)
        for j, bj in enumerate(b)
        if i + j > d
    )


N = D(".218")
H = D(".0196")
L = D(".25")
V = upper(D("1.08") * N / (1 - D("3.05") * N - D("2.21") * H))
U = D(".408") * N * root(1 + V * V)
d = 34


def start():
    cb = frac((5 + 4 * b) / ((2 + b) * (1 + 2 * b)))
    delta = frac(b) ** 2 * D(".002")
    r = D(".0004")
    assert D(".002") / (1 - delta) < 3 * cb * r
    assert 1 + 4 * frac(m) * frac(b) * r / frac(2 * (1 - 2 * m)) < D("1.001")
    assert D(".002") * D("1.001") / (1 - delta) < 3 * cb * r
    M = root(105 * cb * (H + r)) * frac(b)
    assert M < 1 and (1 - M / 8) ** (-8) < D("1.5")
    assert D("1.25") * cb * (H + r) < N * N
    assert D("3.05") * N + D("2.21") * H < 1
    assert frac(b) * root(D(9, 2)) < D(".408")
    assert V < D(".81") and U < 1 and N / (1 - U) < L
    print("PASS lower strip, mean, norm and radius bounds", flush=True)


def check(s0, s, z0, z, N, H, U, V, inner):
    budget = N**2 - s0 * s0 - (1 - U) ** 2 * z0 * z0
    if budget < 0:
        return True
    B = root(budget + (U * z) ** 2)
    v = V
    for _ in range(30):
        af = (
            min(D("3.05") * N, D(".81") * s + D(".68") * z + D("3.05") * B)
            + D("2.21") * H
        )
        at = min(4 * N, D(".91") * s + D(".66") * z + 4 * B) + D("2.3") * H
        ad = min(D("1.4") * N, D(".34") * s + D(".18") * z + D("1.4") * B)
        v = upper(min(v, hyp(D(".754") * s, D(".266") * z) + D(".76") * B + af * v))
        B = upper(
            min(
                B,
                z
                * (
                    hyp(D(".451") * s, D(".56") * z)
                    + D(".83") * B
                    + D(".193") * H
                    + at * v
                ),
            )
        )
    if inner and max(s, z) <= D(".075"):
        assert v < c.V and B < c.B and H < c.H
    vj = hyp(D(".754") * s, D(".266") * z) + D(".067")
    dv = dB = dh = D(1)
    for _ in range(120):
        a, e, f = map(
            upper,
            (
                af * dv + (D(".76") + D("3.05") * vj) * dB + D("2.21") * vj * dh,
                z
                * (
                    at * dv
                    + (D(".83") + 4 * vj) * dB
                    + (D(".193") + D("2.3") * vj) * dh
                ),
                ad * dv + (D(".54") + D("1.4") * vj) * dB,
            ),
        )
        if a + 1 <= dv and e + 1 <= dB and f + 1 <= dh:
            return True
        dv, dB, dh = a + 2, e + 2, f + 2
        if max(dv, dB, dh) > 200:
            return False
    return False


def boxes(N=N, H=H, U=U, V=V, L=L, inner=True):
    if inner:
        assert check(0, D(".075"), 0, D(".075"), N, H, U, V, inner)

    def recurse(s0, s, z0, z, level=0):
        if check(s0, s, z0, z, N, H, U, V, inner):
            return 1
        assert level < 16, (s0, s, z0, z)
        if s - s0 > z - z0:
            m = (s + s0) / 2
            return recurse(s0, m, z0, z, level + 1) + recurse(m, s, z0, z, level + 1)
        m = (z + z0) / 2
        return recurse(s0, s, z0, m, level + 1) + recurse(s0, s, m, z, level + 1)

    print(
        "PASS complementary estimates and residual multipliers, leaves",
        recurse(0, N, 0, L),
        flush=True,
    )


def polynomial_bound(a):
    n, e, f, w = a
    g = frac(m) * (1 + 6 * frac(b) * n)
    u, v, t = [
        frac(m * b) * 6 * val / low(D(".75") ** i) for i, val in enumerate((e, f, w), 1)
    ]
    x = frac(b) * (1 + frac(q) * root(D(4, 3)) * n)
    y = frac(b) * (1 + 4 * frac(q) * n)
    h = 2 * frac(b) * (1 + 6 * frac(q) * n)
    assert min(g, u, v, t, x, y, h) > D(".1")
    p = g * y * u + g * x * v + x * u * u + 2 * g * g * (1 + g)
    r = g * h * u + 2 * g * y * v + g * x * t + x * u * v + 2 * g * u * (2 + 3 * g)
    return (
        g * y * (u * p * p + g * p * r)
        + x * (u * u * p * p + g * u * p * r + g * g * r * r)
        + g * g * (4 + 6 * g) * p * p
        + p**3
        + g**3
    )


C = D(".8")


def comparison():
    v, y, wm = jetbounds(d)
    n = y[0]
    assert ev(v[2:], L) * L**2 < D(".067") and ev(wm, L) < D("4.5")
    assert D("3.8") * tail(n, v, L, d) < D("1e-20")
    assert D("4.7") * tail([D(0)] + n, v, L, d) < D("1e-20")
    assert D("1.4") * tail(n, v, L, d) < D("1e-20")
    assert 71 * (L ** (d + 1) * v[d] + frac(b) * tail([D(0)] + n, wm, L, d)) < D(
        "2e-18"
    )
    assert H + root(8) * N + 71 * L * (1 + 8 * frac(b)) * root(1 + V * V) / low(80) < 8
    de = D("4e-18")
    df = 71 * L * ((1 + 8 * frac(b)) * D("2e-18") + frac(b) * D("4.5") * de) + D(
        "2e-18"
    )
    assert df < D("2e-16") and 24 * de**2 + df**2 / 6 < D("2e-16") ** 2
    assert 6 * frac(m * b) * D("2e-16") / low(D(".75") ** 3) < D("1e-15")
    assert frac(m) * (1 - 6 * frac(b) * N) > D(".2")
    lo = polynomial_bound([ev(r, L) for r in y])
    hi = polynomial_bound([ev(r, C) for r in y])
    err = hi * (L / C) ** (d + 1) + 10 * D("1e-14") * lo
    assert err < frac(c.seed * b * b) * D(".2") ** 3 * D(".001")
    print(
        "PASS degree-34 residual, derivative and axis-independent polynomial estimates",
        flush=True,
    )


def angular():
    a = [D(0)]
    for j, i, line in c.jets(d):
        if j != 0:
            continue
        a.append(sum(abs(x) * up(D(3) ** (2 * i - k)) for k, x in enumerate(line)))
        if i == 1:
            assert a[1] < D(".746") and line[1] == 0
        if i == 2:
            t = -3 * line[2]
            z = -9 * line[0]
            assert line[1] == 0 and t > D("3.84") and z - t > D("12.8")
    assert len(a) == d + 1
    assert frac(c.seed) * (1 + frac(b * b) * ev(a, C)) < 1
    for r in (D(".075"), L):
        assert D(".746") ** 2 / (4 * D("12.8")) - D("3.84") * r * r + r**3 * ev(
            a[3:], r
        ) < -D(".003")
    print("PASS angular exclusion on .075 <= rho <= .25")


if __name__ == "__main__":
    start()
    operators()
    boxes()
    comparison()
    angular()
