"""Order-two phase bootstrap, chart and global transition band. See TWO_DISK.md."""

from argparse import ArgumentParser
from flint import arb, arb_mat, ctx
from fractions import Fraction as D
from functools import lru_cache
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import executable
from hashlib import sha256
import sympy as sy

import low_even
from odd_extend_jets import frac
from odd_extend_bounds import root, low
from odd_maximum import A, X, P, Q, mean, solve_polynomial, ZERO, ONE

ctx.prec = 180
b = Q(5, 41)
q = 1 - b
m = q / 3
p0 = P.legendre_p(5).derivative().derivative().derivative()

seed = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


def rfrom(e):
    y = e.integral().integral() * 2 * q
    return y - (y(1) + y(-1)) / 2 - X * (y(1) - y(-1)) / 2


def line(tilt, d):
    E = [ZERO]
    W = [p0]
    D = [ZERO]
    for n in range(1, d + 1):
        dd = W[n - 1] + sum((b * E[i] * W[n - 1 - i] for i in range(1, n)), ZERO)
        v = dd.integral().integral().integral()
        c = -Q(1, 24) * (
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
        w, t = solve_polynomial(-src, 2, 8, A**3, p0)
        E[n] += t / 24
        D[n] -= q * A * t / 24
        corr = sum((E[i] * W[n - i] for i in range(1, n + 1)), ZERO)
        w -= b * p0 * mean(A**3 * p0 * corr) / mean(A**3 * p0**2)
        W.append(w)
        # Test the undivided jet identity at all x, including its constant.
        transport = A * W[n - 1].derivative() + 3 * A.derivative() * W[n - 1]
        for i in range(1, n):
            transport += (
                D[i] * W[n - 1 - i].derivative() + 3 * D[i].derivative() * W[n - 1 - i]
            )
        assert transport + 24 * E[n].derivative().derivative() == ZERO
        assert E[n].derivative().derivative().derivative() == dd
        assert mean(A**3 * p0 * (w + b * corr)) == 0
        assert mean(E[n] * P.legendre_p(5)) == (Q(1, 11) if n == 1 else 0)
    g = P([m] + [m * b * h(-1) for h in E[1:]])
    u = P([m * b * h.derivative()(-1) for h in E])
    a = P([2 * b] + [b * h.derivative()(-1) for h in D[1:]])
    ap = P([2 * b] + [-b * h.derivative()(1) for h in D[1:]])
    e = P([Q(0)] + [b * h(-1) for h in W[:d]])
    p = a * u + 2 * g * (1 - g)
    K = 2 * g * p * (-3 * a**3 * e / 10 + 2 * (1 - g) * (p - g))
    # Reconstruct the same conserved value in the opposite orientation.
    gr = P([m] + [m * b * h(1) for h in E[1:]])
    ur = P([-m * b * h.derivative()(1) for h in E])
    er = P([Q(0)] + [-b * h(1) for h in W[:d]])
    pr = ap * ur + 2 * gr * (1 - gr)
    kr = 2 * gr * pr * (-3 * ap**3 * er / 10 + 2 * (1 - gr) * (pr - gr))
    assert K[0] == seed and all(K[i] == kr[i] for i in range(d + 1))
    K = (K / seed - 1) / (b * b)

    def log(y):
        r = [Q(0)]
        for i in range(1, d + 1):
            r.append(
                (y[i] - sum(j * r[j] * y[i - j] for j in range(1, i)) / Q(i)) / y[0]
            )
        return P(r)

    return K, log(ap) - log(a)


def jets(d):
    vals = [line(i, d) for i in range(d + 1)]
    for f in (0, 1):
        for k in range(1, d + 1):
            if k % 2 != f:
                assert all(not v[f][k] for v in vals)
                continue
            out = ZERO
            bas = ONE
            for i in range(k + 1):
                out += (vals[i][f][k] - out(i)) * bas / bas(i)
                bas *= P([-i, 1])
            assert all(out(i) == v[f][k] for i, v in enumerate(vals))
            yield f, k, [frac(out[i]) for i in range(k + 1)]


if not __debug__:
    raise RuntimeError("Enable assertions.")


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
    """Exact coefficient and squared normalization, i=output."""
    c = i * (i + 1) - 6
    factor = scale(j, 0) * scale(k, 3)
    f = t = Q(0)
    if i == 2:
        t = -2 * mean(A**3 * p(2, 2) * nu(j).derivative() * p(k, 3)) / 24
        return f, t, Q(0), factor * scale(2, 2) * 840
    factor *= scale(i, 3)
    ew = mean(A**3 * p(i, 3) * p(j, 0) * p(k, 3))
    raw = mean(
        A**3
        * (
            (c * nu(j) - 24 * b * p(j, 0)) * p(i, 3)
            - 2 * c * nu(j).derivative() * p(i, 2)
        )
        * p(k, 3)
    )
    h = Q(0)
    if i == 5:
        h = -raw / 24
        return f, t, h, factor
    f = raw / (24 - c)
    return f, f + b * ew, h, factor


def operators():
    n = 22

    @lru_cache(None)
    def entry(i, j, k, idx):
        if i + j < k or j + k < i or i + k < j or (i + j + k) % 2:
            return arb(0)
        f, t, h, mul = tensor(i, j, k)
        if idx == 1 and i >= 3:
            mul *= D(20160 * factorial(i - 3), factorial(i + 3))
        return arb((f, t, h)[idx]) * (arb(mul.numerator) / mul.denominator).sqrt()

    for idx in (0, 1):
        z = arb
        n0 = n + 1
        d = n0 * (n0 + 1) - 6
        g = d - 24
        mult = (
            (arb(20160) * factorial(n0 - 3) / factorial(n0 + 3)).sqrt()
            if idx
            else arb(1)
        )

        def tail(a, s):
            return (
                mult
                * (
                    d * a
                    + 4 * arb(q) * z(d).sqrt() / z(3).sqrt()
                    + arb(b) * (d if idx else 24) * s
                )
                / g
            )

        for j in (-1, 0, 1, 5):
            mat = [
                [entry(i, j, k, idx) for k in range(3, n + j + 1) if k != 5]
                if j > 0
                else [entry(i, k, 5, idx) for k in range(2 + j, n + 6) if j or k != 5]
                for i in range(2, n + 1)
            ]
            u = arb_mat(mat)
            y = u * u.transpose()
            for _ in range(6):
                y = y * y
            trace = sum(y[i, i] for i in range(y.nrows()))
            if j <= 0:
                k = (n - 4) * (n - 3)
                s = (z(11) / 2).sqrt()
                w = tail(2 * arb(q) * s / z(k * (k - 2)).sqrt(), s)
            else:
                s = z(2 * j + 1).sqrt()
                a = (
                    arb(q) / z(3).sqrt()
                    if j == 1
                    else 2 * arb(q) * s / z(840).sqrt() / z(2).sqrt()
                )
                w = tail(a, s)
                assert (
                    sum(entry(i, j, 5, idx) ** 2 for i in range(2, 11))
                    < z({1: ("1.013", ".669"), 5: (".306", ".588")}[j][idx]) ** 2
                )
                assert (
                    sum(entry(5, j, k, 2) ** 2 for k in range(3, 11) if k != 5)
                    < z(".378" if j == 1 else ".117") ** 2
                )
            goal = z(
                {
                    -1: ("1.26", ".95"),
                    0: (".729", ".797"),
                    1: ("1.002", "1.391"),
                    5: (".618", ".591"),
                }[j][idx]
            )
            assert w < goal and trace < (goal**2 - w**2) ** 64
    assert sum(entry(5, j, 5, 2) ** 2 for j in range(1, 11)) < arb(".435") ** 2
    assert D(".378") ** 2 + D(".117") ** 2 < D(".396") ** 2
    for j in range(n + 6):
        assert (A * nu(j)).derivative().derivative() == 2 * q * p(j, 0)
    q0 = frac(q)
    v0 = q0 / low(3)
    v1 = 2 * v0
    C = [[], []]
    vals = [[], []]
    for i in range(3, 151):
        if i == 5:
            continue
        lam = i * (i + 1)
        c = lam - 6
        gap = abs(lam - 30)
        r = root(D(20160, factorial(i + 3) // factorial(i - 3)))
        for z, mul, w in [(0, D(1), 24), (1, r, c)]:
            vals[z].append(
                (
                    mul * c / gap,
                    mul * 2 * root(c) / gap,
                    mul**2 * w**2 * frac(b) ** 2 * D(2 * i + 1, 2 * gap**2),
                )
            )
        C[0].append((c * q0 + 24 * frac(b)) / gap)
        C[1].append(r * c / gap)
    for z, val in enumerate(vals):
        u, v, e = zip(*val)
        a = v0 * max(u) + v1 * max(v) + root(sum(e) + D(10, 150**2))
        assert max(C[z]) < D("2.81" if z else "2.88")
        assert max(u) > D("1.01") and max(v) > D(".02")
        if z:
            assert a * a + (2 * root(840) * v1 / 24) ** 2 < D("4.67") ** 2
        else:
            assert a < D("3.58")
    # Tail beyond 150, including the 10/150² added above.
    assert 20160 * 151**6 < 150**2 * (151**2 - 9) ** 3
    assert D(24, 151**2) < D(".002") and 2 * root(D("1.002")) / 151 < D(".02")
    assert 150 * D("1.002") / 151 < 1 and D(303, 302) * 24**2 * frac(b) ** 2 < 20
    assert v0 + 2 * v1 / low(24) + frac(b) * root(D(11, 2)) < D("1.21")
    assert root(D(11, 2)) < D("2.35")
    print("PASS order-two bilinear operators, finite columns and tails", flush=True)


R, V, B, H, N, DEN = map(D, (".135", ".29", ".035", ".044", ".14", ".971"))
radius, inner, order = D(".075"), D(".037"), 44
eps = D(".005")
delta = eps * frac(b * b)


def chart():
    assert R**2 + B**2 < N**2
    assert D(".435") * B + (D(".396") * R + D("1.21") * B) * V < H
    assert 1 - frac(b) * (H + D("2.35") * (B + N * V)) > DEN

    def fg(a, c):
        return D(a) + D(c) * V

    assert (
        R * root(fg("1.013", "1.002") ** 2 + fg(".306", ".618") ** 2)
        + fg(".729", "3.58") * B
        + D("2.88") * H * V
        < V
    )
    for i in range(200):
        z = R * D(i + 1, 200)
        s = R * root(1 - D(i, 200) ** 2)
        assert (
            z
            * (
                fg(".669", "1.391") * s
                + fg(".588", ".591") * z
                + fg(".797", "4.67") * B
                + D("2.81") * H * V
            )
            < B * DEN
        )
    gm, gb, gq = map(frac, (m, b, q))
    assert gq * (H + N / low(3)) < D(".12")
    # Complex majorants.
    M = D("4.5")
    d3 = root(20160) * R * (1 + gb * M) * root(1 + V * V) / DEN
    assert H + root(8) * N + d3 / low(80) < M
    assert gm * (1 - gb * M) > D(".13") and gm * (1 + gb * M) < D(".46")
    d1 = root(6 * N**2 + d3 * d3 / 60)
    d2 = root(24 * N**2 + d3 * d3 / 6)
    gp = D(".46")
    inv = 1 / D(".13")
    u, v, w = [
        3 * gm * gb * x / low(D(".75") ** j) for j, x in enumerate((d1, d2, d3), 1)
    ]
    a = gb * D("1.12")
    y = gb * (1 + 4 * gq * root(H**2 + N**2))
    h = 2 * gb * (1 + gq * M)
    p = y * u + a * v + a * u * u * inv + 2 * gp * (1 + gp)
    dp = (
        h * u
        + 2 * y * v
        + a * w
        + y * u * u * inv
        + 2 * a * u * v * inv
        + a * u**3 * inv**2
        + 2 * u * (1 + 2 * gp)
    )
    U = u * inv
    cap = (
        gp
        * (
            y * (2 * U * p * p + p * dp)
            + a * (U**2 * p * p + U * p * dp + dp * dp)
            + (4 + 6 * gp) * p * p
        )
        + p**3
    )
    assert (cap / frac(seed) + 1) / gb**2 < 10**8
    assert 2 * D(".12") / D(".88") < D(".5")
    # Capture, including the projection used to normalize the actual mode.
    n = radius
    hh = D(".003")
    d = 1 - D("3.58") * n - D("2.88") * hh
    assert d > 0
    vv = D("1.26") * n / d
    den = 1 - gb * (hh + D("2.35") * n * root(1 + vv**2))
    assert vv < V and den > 0
    assert n * (D(".95") * n + (D("4.67") * n + D("2.81") * hh) * vv) < B * den
    print(
        "PASS order-two chart through .135, complex majorants and real capture",
        flush=True,
    )


def curvature():
    norms = [{}, {}]
    for f, i, row in jets(order):
        if i == 1:
            assert row[0] == 0 and row[1] == -2 * frac(q) / 3
            assert low(3) * abs(row[1]) > 1
        if i == 2:
            zz, sz, ss = -11 * row[0], -row[1], -3 * row[2]
            assert 4 < ss < 17 and 4 < zz < 17 and sz < 0
            for val in [4, 17]:
                assert (ss - val) * (zz - val) > 33 * sz * sz / 4
        norms[f][i] = sum(
            abs(x) * root(3**j * 11 ** (i - j)) for j, x in enumerate(row)
        )
    assert set(norms[0]) == set(range(2, order + 1, 2))
    assert set(norms[1]) == set(range(1, order, 2))
    major = (10**8 + 1, 1)
    e = D(".002")
    for j, row in enumerate(norms):
        assert sum(x * R**i for i, x in row.items()) < (D(".5") if j else 1)
        drift = sum(
            i * (i - 1) * x * inner ** (i - 2) for i, x in row.items() if i >= 3
        )
        drift += 2 * major[j] * ((inner + e) / R) ** (order + 1) / e**2
        assert drift < D(".25")
    extra = sum(x * radius ** (i - 2) for i, x in norms[0].items() if i >= 4)
    extra += major[0] * (radius / R) ** (order + 1) / radius**2
    assert extra < D(".2") and D("3.8") * inner**2 > eps
    assert 1 - D(".25") * inner > D(".99")
    assert 7 / (35 * inner) > D(".25") / D(".99")
    print(
        "PASS both axis evaluations on 45 exact rays, normalized quadratic form",
        flush=True,
    )
    print(
        "PASS annulus .037 through .075, curvature, slope gradient and winding",
        flush=True,
    )


windows = [(D(".75"), None, None), (D(5), ".032", "1.125"), (D(12), ".013", ".39")]


def cpp(d, z, w):
    def literal(x):
        return float(x).hex()

    source = low_even.source(2)
    assert (
        sha256(source.encode()).hexdigest()
        == "79495c5a7e2395b1539c57d25a8a20dfc442dea43cbf96bc7b5c8a9b3df91efe"
    )
    for name, k in zip("glj", (3, 2, 1)):
        assert D(float(k * d)) == k * d
        code = f"{name} = {name} - "
        source = low_even.replace(source, code + literal(k / 2), code + literal(k * d))
    assert D(float(60 - d)) == 60 - d
    source = low_even.replace(
        source, "j.h < " + literal(59.5), "j.h < " + literal(60 - d)
    )
    if z:
        source = low_even.replace(
            source, "for (int n = 0; n < 7;", "for (int n = 6; n < 7;"
        )
        source = low_even.replace(source, "I(-.03659, .00610)", f"I(-{z}, .00610)")
        source = low_even.replace(
            source, "I(-7., 0.), I(0., 7.)", f"I(-{w}, 0.), I(0., {w})"
        )
    return source


def replay():
    with TemporaryDirectory(prefix="pc3461-two-disk-") as tmp:
        work = Path(tmp)
        name = "verify_order_two"
        (work / (name + ".py")).write_text(low_even.checked(name + ".py"))
        for window in windows:
            source = cpp(*window)
            print(
                "Retained entropy",
                window[0],
                "source",
                sha256(source.encode()).hexdigest(),
                flush=True,
            )
            (work / (name + ".cpp")).write_text(source)
            run([executable, "-B", name + ".py"], check=True, cwd=work)


def phase():
    gb, gm, gq = map(frac, (b, m, q))
    beta = 2 - 4 * gm
    cb = frac((5 + 4 * b) / ((2 + b) * (1 + 2 * b)))
    a = 1 - gb * cb
    assert a == D(8, 29) + D(8, 17)
    assert frac(seed) == D(197641728, 4750104241)
    assert frac(seed) * (1 - delta) > D(26, 625)
    assert (1 + delta / 2) ** 3 * (1 - delta) > 1
    assert gq / gb * (
        (1 - a) * (32 / (3 * D("3.14") ** 2) - 1) / (1 + low(a)) ** 2 + delta / (1 - a)
    ) < D(".05")
    hmin = D(".001")
    assert eps / (1 - delta) < 3 * cb * hmin
    assert (1 + 4 * gm * gb * hmin / beta) / (1 - delta) < D("1.001")
    assert D(float(".00610")) > gb / 20

    def step(d, C, h, ua, ub, n, di, xi):
        h, ua, ub, n, di, xi = map(D, (h, ua, ub, n, di, xi))
        s = C * delta / d
        assert s / (3 * cb * gb**2) < h and hmin < h
        U = 3 * gb * h + root(96 * s / 11)
        assert U < 1 and (1 - U / 128) ** (-128) < ua < ub**2
        y = sy.Symbol("Y")
        z, c = sy.Rational(ua), sy.Rational(ub)
        poly = sy.Poly(c * (y**2 - z) ** 2 - 3 * z**2 * (y - 1) ** 2 * (y - c), y)
        assert poly.count_roots(c, sy.oo) == 0
        assert s * ub / (3 * gb**2) < n * n
        assert gq * (h + n / low(3)) < di < 1
        assert (1 + di) / (1 - di) < xi**2
        w = (xi - 1) * (xi + D(11, 7)) + gq * n / (low(3) * (1 - di))
        print(
            "PASS retained entropy d =",
            d,
            "norm <",
            n,
            "phase factor <",
            xi,
            flush=True,
        )
        return gb * di, w, xi, s

    c = 60 * D("1.001")
    z, w, _, _ = step(
        windows[0][0], c, ".0642", "1.287", "1.14", ".391", ".2547", "1.298"
    )
    assert z < D(float(windows[1][1])) and w < D(float(windows[1][2]))
    z, w, _, _ = step(
        windows[1][0], c, ".0097", "1.097", "1.06", ".146", ".083", "1.09"
    )
    assert z < D(float(windows[2][1])) and w < D(float(windows[2][2]))
    _, _, xi, s = step(
        windows[2][0], c, ".0041", "1.061", "1.04", ".094", ".052", "1.054"
    )
    import verify_order_two as v

    avg = sy.integrate(v.jj, (v.x, 0, 1))
    assert avg == sy.Rational(63104, 1925)
    assert sy.Poly(v.jj - 20, v.x).count_roots(0, 1) == 0 and v.jj.subs(v.x, 0) > 20
    assert (
        D(63104, 1925) * xi**2
        + 40 * D(".001")
        + 20 * root((4 * D("1.001") + 2) * s / 3)
        < 38
    )
    step(windows[2][0], 38, ".003", "1.048", "1.03", radius, ".042", "1.044")
    print(
        "PASS phase windows, weighted entropy and real entrance estimates", flush=True
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--skip-matrices", action="store_true", help="omit all three C++ replays"
    )
    args = parser.parse_args()
    phase()
    operators()
    chart()
    if not args.skip_matrices:
        replay()
    curvature()
    if args.skip_matrices:
        print("Skipped all three matrix replays. Global counts require these checks.")
    else:
        print(
            "PASS order-two angular and slope counts from K =", frac(seed) * (1 - delta)
        )
