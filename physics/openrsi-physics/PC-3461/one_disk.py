"""Order-one volume chart and signed counts. See ONE_DISK.md."""

from fractions import Fraction as D
from math import factorial
from functools import lru_cache
from odd_maximum import A, X, ZERO, ONE, P, Q, mean, solve_polynomial
from odd_extend_jets import frac
from odd_extend_bounds import root, low
import verify_odd_peaks as shooting

if not __debug__:
    raise RuntimeError("Enable assertions.")

b = Q(5, 26)
q = 1 - b
m = q / 3
seed = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
R = D(".11")
rho = D(".06")
H, V, B = map(D, (".063", ".195", ".022"))


@lru_cache(None)
def p(i, s):
    r = P.legendre_p(i)
    for _ in range(s):
        r = r.derivative()
    return r


def scale(i, s):
    return D((2 * i + 1) * factorial(i - s), factorial(i + s))


@lru_cache(None)
def nu(i):
    if i == 0:
        return P([-q])
    if i == 1:
        return -q * X / 3
    return 2 * q * A * p(i, 2) * factorial(i - 2) / factorial(i + 2)


def tensor(i, j, k):
    """Exact coefficient and its common squared normalization, i=output."""
    c = i * (i + 1) - 6
    factor = scale(j, 0) * scale(k, 3)
    f = t = Q(0)
    if i == 2:
        t = -2 * mean(A**3 * p(2, 2) * nu(j).derivative() * p(k, 3)) / 14
        return f, t, Q(0), factor * scale(2, 2) * 210
    factor *= scale(i, 3)
    ew = mean(A**3 * p(i, 3) * p(j, 0) * p(k, 3))
    raw = mean(
        A**3
        * (
            (c * nu(j) - 14 * b * p(j, 0)) * p(i, 3)
            - 2 * c * nu(j).derivative() * p(i, 2)
        )
        * p(k, 3)
    )
    h = Q(0)
    if i == 4:
        h = -raw / 14
    else:
        f = raw / (14 - c)
    return f, f + b * ew, h, factor


def constants():
    # Global bilinear bounds, Euclidean norm on the two coefficient spaces.
    q0 = frac(q)
    v0 = q0 / low(3)
    v1 = 2 * v0
    vals = [[], []]
    assert 2 * D(5, 4) ** 2 < D("1.8") ** 2
    for i in range(3, 151):
        if i == 4:
            continue
        lam = i * (i + 1)
        c = lam - 6
        gap = abs(lam - 20)
        r = root(D(5040, factorial(i + 3) // factorial(i - 3)))
        for z, mul, w in [(0, D(1), 14), (1, r, c)]:
            vals[z].append(
                (
                    mul * c / gap,
                    mul * 2 * root(c) / gap,
                    mul**2 * w**2 * frac(b) ** 2 * D(2 * i + 1, 2 * gap**2),
                )
            )
        assert (c * q0 + 14 * frac(b)) / gap < D("2.21") and r * c / gap < D("2.3")
    # i>150: gap>=i², c/gap<=1.001, k4/k_i<75/i³.
    for z, val in enumerate(vals):
        u, v, e = zip(*val)
        assert max(u) > D("1.001") and max(v) > D(".02")
        # tail squared sum bounded by 10 * sum i^-3 in both cases.
        a = v0 * max(u) + v1 * max(v) + root(sum(e) + D(5, 150**2))
        if z == 0:
            assert a < D("3.05")
        else:
            t2 = 2 * root(210) * v1 / 14
            assert a * a + t2 * t2 + frac(b) ** 2 * D(9, 2) < 16
    assert v0 + 2 * v1 / low(14) + frac(b) * root(D(9, 2)) < D("1.4")

    # Low rows. With i<=16 and j=1 or 4, only k<=20 is needed.
    # With k=4 only j<=20 is needed.
    for i in range(2, 21):
        assert (A * nu(i)).derivative().derivative() == 2 * q * p(i, 0)
    F = {}
    T = {}
    h = {}
    for i in range(2, 17):
        for j in range(1, 21):
            for k in range(3, 21) if j in (1, 4) else [4]:
                f, t, o, mul = tensor(i, j, k)
                F[i, j, k] = root(frac(f) ** 2 * mul)
                r2 = D(5040 * factorial(i - 3), factorial(i + 3)) if i >= 3 else 1
                T[i, j, k] = root(frac(t) ** 2 * mul * r2)
                if i == 4 and k == 4:
                    h[j] = root(frac(o) ** 2 * mul)
                if j == 1 or j == 4:
                    assert not (i + j + k) % 2 or (f == t == o == 0)
    assert h[1] < D("1e-10") and h[4] < D(".1308")
    assert sum(v * v for j, v in h.items() if j >= 2) < D(".54") ** 2
    # High-output operator, i>=17.
    assert D(300, 286) < D("1.06")
    assert 2 * root(300) / 286 < D(".122")
    assert root(D(5040 * factorial(14), factorial(20))) < D(".015")
    for z, coef in enumerate([F, T]):
        for j in (1, 4):
            rows = [
                sum(coef[i, j, k] for k in range(3, 21) if k != 4) for i in range(2, 17)
            ]
            cols = [
                sum(coef[i, j, k] for i in range(2, 17)) for k in range(3, 21) if k != 4
            ]
            assert max(rows) * max(cols) < D(".96") ** 2
            assert (
                sum(coef[i, j, 4] ** 2 for i in range(2, 17))
                < D(".754" if z == 0 else ".56") ** 2
            )
        assert (
            sum(coef[i, j, 4] ** 2 for i in range(2, 17) for j in range(1, 21))
            < D("1.22") ** 2
        )

        # Upper bound for each kernel on the high rows.
        def tail(a0, a1, e):
            return (D(".015") if z else 1) * (
                D("1.06") * a0
                + D(".122") * a1
                + (D("1.06") if z else D(14, 286)) * frac(b) * e
            )

        assert D(".96") ** 2 + tail(v0, v1, 3) ** 2 < D("1.25") ** 2
        # For output i>=17, k=4, only input j>=13 contributes.
        assert (
            D("1.22") ** 2
            + tail(2 * q0 * root(D(9, 2)) / low(182 * 180), v1, root(D(9, 2))) ** 2
            < D("1.3") ** 2
        )
    print("PASS order-one Jacobi operators and high-mode tails", flush=True)


def chart():
    assert (
        D(".754") * R
        + D("1.3") * B
        + (D("1.8") * R + D("3.05") * B + D("2.21") * H) * V
        < V
    )
    assert (
        R
        * (
            D(".56") * R
            + D("1.3") * B
            + D(".193") * H
            + (D("1.8") * R + 4 * B + D("2.3") * H) * V
        )
        < B
    )
    assert D(".1308") * R + D(".54") * B + D("1.4") * (R + B) * V < H
    b0 = frac(b)
    m0 = frac(m)
    q0 = frac(q)
    N = R + B
    Y = root(H**2 + N**2)
    v = q0 * (H + N / low(3))
    assert v < D(".12") and 2 * v / (1 - v) < D(".28")
    s = D("1.7")
    J = root(5040) * R * (1 + b0 * s) * root(1 + V * V)
    assert H + root(8) * N + J / low(80) < s
    assert m0 * (1 + b0 * s) < D(".36") and m0 * (1 - b0 * s) > D(1, 6)
    # On |x|<=1/2 take one point giving all three inequalities.
    gp = m0 * b0 * root(6) / low(D(".75")) * root(6 * N * N + J**2 / 60)
    gpp = m0 * b0 * root(6) / D(".75") * root(24 * N * N + J**2 / 6)
    gppp = m0 * b0 * root(6) / low(D(".75") ** 3) * J
    g = D(".36")
    a = b0 * (1 + v)
    ap = b0 * (1 + 4 * q0 * Y)
    app = 2 * b0 * (1 + q0 * s)
    p = ap * gp + a * gpp + 6 * a * gp**2 + 2 * g * (1 + g)
    dp = (
        app * gp
        + 2 * ap * gpp
        + a * gppp
        + 6 * ap * gp**2
        + 12 * a * gp * gpp
        + 36 * a * gp**3
        + 2 * gp * (1 + 2 * g)
    )
    u = 6 * gp
    K = (
        g
        * (
            ap * (2 * u * p * p + p * dp)
            + a * (u * u * p * p + u * p * dp + dp * dp)
            + (4 + 6 * g) * p * p
        )
        + p**3
    )
    assert (1 + K / frac(seed)) / b0**2 < 10**6
    print(
        "PASS complex ball R=.11, angular majorant 10^6 and ratio majorant .28",
        flush=True,
    )


def capture():
    shooting.ctx.prec = 448
    g, u, a, e = shooting.peak(1)
    ball = shooting.B
    p = a * u + 2 * g * (1 - g)
    K0 = 2 * g * p * (-3 * a**3 * e / 10 + 2 * (1 - g) * (p - g))
    for tgt, sign in [
        ("0.03849163513575257036639", 1),
        ("0.03849163513575257036641", -1),
    ]:
        r = D(tgt)
        assert sign * (K0 - ball(r.numerator) / r.denominator) > 0
    b0 = frac(b)
    bb = ball(5) / 26
    sigma2 = (2 * bb - a) / (2 * bb * (1 - bb))
    s = D(".06")
    assert 0 < sigma2 < ball(".053") ** 2
    cb = (5 + 4 * b0) / ((2 + b0) * (1 + 2 * b0))
    assert 21 * cb < D("7.3") ** 2
    assert 1 / (1 - root(5) * D("7.3") * b0 * s) < D("1.24")
    n = root(D("1.24") * cb) * s
    h = s * s
    assert h < H
    v = D("1.3") * n / (1 - D("3.05") * n - D("2.21") * h)
    assert v < V
    z = n / (1 - root(D(9, 2)) * b0 * root(h * h + n * n) * root(1 + v * v))
    assert root(h * h + n * n) / (
        1 - root(D(9, 2)) * b0 * root(h * h + n * n) * root(1 + v * v)
    ) < D(".096")
    s1 = D(".047")
    h1 = s1 * s1
    n1 = root(D("1.24") * cb) * s1
    assert root(n1**2 + h1**2) / (
        1 - root(D(9, 2)) * b0 * root(h1 * h1 + n1 * n1) * root(1 + v * v)
    ) < D(".075")
    assert z * (D("1.3") * n + D(".193") * h + (4 * n + D("2.3") * h) * v) < B
    print("PASS shooting peak and real capture at sigma <= .06", flush=True)


def rfrom(e):
    y = e.integral().integral() * 2 * q
    return y - (y(1) + y(-1)) / 2 - X * (y(1) - y(-1)) / 2


def line(tilt, d):
    E = [ZERO]
    W = [X]
    D = [ZERO]
    for n in range(1, d + 1):
        dd = W[n - 1] + sum((b * E[i] * W[n - 1 - i] for i in range(1, n)), ZERO)
        v = 105 * dd.integral().integral().integral()
        c = -Q(105, 14) * (
            W[n - 1][1]
            + sum(
                D[i][0] * W[n - 1 - i][1] + 3 * D[i][1] * W[n - 1 - i][0]
                for i in range(1, n)
            )
        )
        v += X * X * c / 2
        v = v - mean(v) + X * ((tilt if n == 1 else 0) - 3 * mean(v * X))
        E.append(v)
        D.append(rfrom(v))
        src = sum(
            (
                D[i] * W[n - i].derivative().derivative()
                + 4 * D[i].derivative() * W[n - i].derivative()
                + 28 * m * E[i] * W[n - i]
                for i in range(1, n + 1)
            ),
            ZERO,
        )
        w, t = solve_polynomial(-src, 1, 8, A**3, X)
        E[n] += t / 14
        D[n] -= q * A * t / 14
        W.append(w)
    g = P([m] + [m * b * h(-1) for h in E[1:]])
    u = P([m * b * h.derivative()(-1) for h in E])
    a = P([2 * b] + [b * h.derivative()(-1) for h in D[1:]])
    ap = P([2 * b] + [-b * h.derivative()(1) for h in D[1:]])
    e = P([Q(0)] + [105 * b * h(-1) for h in W[:d]])
    p = a * u + 2 * g * (1 - g)
    K = 2 * g * p * (-3 * a**3 * e / 10 + 2 * (1 - g) * (p - g))
    assert K[0] == seed
    K = (K / seed - 1) / (b * b)

    def log(y):
        r = [Q(0)]
        for i in range(1, d + 1):
            r.append(
                (y[i] - sum(j * r[j] * y[i - j] for j in range(1, i)) / Q(i)) / y[0]
            )
        return P(r)

    return K, log(ap) - log(a), P([mean(e) for e in E])


def jets(d):
    pts = list(range(0, d // 2 + 2))
    vals = [line(i, d) for i in pts]
    yield 2, 0, [frac(vals[0][2][i]) * 3**i for i in range(d + 1)]
    for flag in (0, 1):
        for k in range(1, d + 1):
            out = ZERO
            bas = ONE
            for i in pts[flag:]:
                y = vals[i][flag][k] / (i if flag else 1)
                out += (y - out(i * i)) * bas / bas(i * i)
                bas *= P([-i * i, 1])
            assert 2 * out.degree() + flag <= k
            yield (
                flag,
                k,
                [frac(out[i // 2]) if i % 2 == flag else 0 for i in range(k + 1)],
            )


def verify_jets(d=50):
    rows = [[], []]
    for flag, k, v in jets(d):
        if flag == 2:
            assert v[0] == 0 and v[1] > D(".1307")
            outer = D(".096")
            t = sum(abs(a) * R**i for i, a in enumerate(v))
            assert t + H < D(".1")
            err = sum(abs(a) * outer ** (i - 1) for i, a in enumerate(v) if i >= 2)
            err += D(".1") * (outer / R) ** (d + 1) / outer
            assert (v[1] - err) * rho > D(".06") ** 2
            print("PASS reflection-fixed separation")
        else:
            rows[flag].append(v)
    for flag, seq in enumerate(rows):
        c = [
            sum(abs(a) * root(3) ** i * 3 ** (k - i) for i, a in enumerate(row))
            for k, row in enumerate(seq, 1)
        ]
        price = sum(a * R**i for i, a in enumerate(c, 1))
        bound = D("1") if flag else D(1000001)
        assert price + (D(".28") if flag else 10**6) < bound
        eps = D(".00245")
        drift = 2 * bound * ((rho + eps) / R) ** (d + 1) / eps**2 + sum(
            i * (i - 1) * a * rho ** (i - 2) for i, a in enumerate(c, 1) if i >= 3
        )
        if flag:
            assert seq[0][1] == -2 * frac(q) / 3
            assert drift + 2 * c[1] < D(".36")
            assert abs(seq[0][1]) * low(3) - D(".36") * rho > D(".9")
            assert D(".36") * (D(".746") + 34 * rho) < 7 * D(".9")
            print("PASS ratio gradient and signed extrema")
        else:
            assert seq[0][1] == seq[1][1] == 0 and 0 < seq[0][0] and c[0] < D(".746")
            t = -3 * seq[1][2]
            z = -9 * seq[1][0]
            assert t > D("3.84") and z - t > D("12.8")
            assert drift < D(".5") and 2 * t - drift > 7 and 2 * z + drift < 34
            for r in (rho, D(".075")):
                err = sum(a * r**i for i, a in enumerate(c, 1) if i >= 3)
                err += bound * (r / R) ** (d + 1)
                assert D(".746") ** 2 / (4 * D("12.8")) - D("3.84") * r * r + err < -D(
                    ".002"
                )
            print("PASS angular Hessian, boundary and annulus to .075")


if __name__ == "__main__":
    constants()
    chart()
    capture()
    verify_jets()
