"""Transverse regular sections at fixed K. See ANGULAR_SECTIONS.md."""

from fractions import Fraction as Q
from flint import arb as A, arb_poly as P, ctx
from shot_examples import AXIS_CASES, CASES, check_germ, conv, rat
from angular_orders import seed
from shot_examples import advance as base_advance

if not __debug__:
    raise RuntimeError("Use assertions.")


def sym(x):
    return A(0, abs(x).upper())


def mx(xs):
    return max(x.upper() for x in xs)


def series(g, a0, lam, dg, da, dl, N=80):
    # Differentiate in the supplied parameter direction.
    G, a, d, e, C = [g], [a0], [A(1)], [-A(10) / 3], [6 * g - 2]
    B, b, D, E = [dg], [da], [A(0)], [A(0)]
    assert abs(g) + abs(dg) / 64 < rat(".5") and abs(a0) + abs(da) / 64 < rat(".1")
    assert abs(lam) + abs(dl) / 64 < 1
    for i in range(N):

        def op(y, c=C):
            return sum((2 * (i - j) * c[j] * y[i - j] for j in range(i)), A(0))

        def cd(y, z):
            return conv(C, z, i) + 6 * conv(B, y, i)

        def dp(y, z):
            return op(z) + 6 * op(y, B)

        G.append((a[i] + op(G)) / (i + 1))
        a.append((lam * d[i] + conv(C, a, i) + op(a)) / (i + 1))
        d.append((2 * conv(C, d, i) + conv(G, e, i) + op(d)) / (i + 1))
        e.append((-10 * d[-1] + 3 * conv(C, e, i) + op(e)) / (i + 4))
        B.append((b[i] + dp(G, B)) / (i + 1))
        b.append((dl * d[i] + lam * D[i] + cd(a, b) + dp(a, b)) / (i + 1))
        D.append((2 * cd(d, D) + conv(B, e, i) + conv(G, E, i) + dp(d, D)) / (i + 1))
        E.append((-10 * D[-1] + 3 * cd(e, E) + dp(e, E)) / (i + 4))
        C.append(6 * G[-1])
    # The directional disk |h|<=1/64 keeps all three inputs within the germ bounds.
    err = sym(A(4) / 3 / 4 ** (N + 1))
    ar = []
    for j, row in enumerate(((G, a, d, e), (B, b, D, E))):
        x, y, v, w = [
            P(u)(A(1) / 1024) + err * s * (64**j) for u, s in zip(row, [1, 1, 2, 10])
        ]
        ar.extend([x, y / 32, A(32 if j == 0 else 0), v / 1024, -w / 32768])
    return ar


def rhs(z, m, dl_scaled):
    G, a, r, u, v, B, b, R, U, V = z
    return [
        a,
        r * a * 0.5 + u * m,
        G * 6 - 2 - r * r * 0.5,
        r * u - G * v,
        u * 10 - 3 * r * v * 0.5,
        b,
        (r * b + R * a) * 0.5 + U * m + u * dl_scaled,
        6 * B - r * R,
        r * U + R * u - B * v - G * V,
        10 * U - 3 * (r * V + R * v) * 0.5,
    ]


def advance(z, m, dlam, h, n=38):
    # Scale the five tangent coordinates by the same fixed number in this step.
    scale = mx([A(20), *(abs(x) for x in z[5:])])
    dl_scaled = dlam / scale
    G, a, r, u, v, B, b, R, U, V = rows = [
        [x if j < 5 else x / scale] for j, x in enumerate(z)
    ]
    for i in range(n):
        k = h / (i + 1)

        def c(x, y):
            return conv(x, y, i)

        terms = [
            a[i],
            c(r, a) / 2 + m * u[i],
            6 * G[i] - (2 if i == 0 else 0) - c(r, r) / 2,
            c(r, u) - c(G, v),
            10 * u[i] - 3 * c(r, v) / 2,
            b[i],
            (c(r, b) + c(R, a)) / 2 + m * U[i] + dl_scaled * u[i],
            6 * B[i] - c(r, R),
            c(r, U) + c(R, u) - c(B, v) - c(G, V),
            10 * U[i] - 3 * (c(r, V) + c(R, v)) / 2,
        ]
        for x, t in zip(rows, terms):
            x.append(k * t)
    p = list(map(P, rows))
    high = rhs(p, m, dl_scaled)
    D = mx(sum((abs(c).upper() for c in list(w)[n:]), A(0)) for w in high)
    tube = rat("1e-12")
    G, a, r, u, v, B, b, R, U, V = [
        sum((abs(c).upper() for c in w), A(0)) + tube for w in p
    ]
    L = mx(
        [
            A(1),
            (r + a + R + b) / 2 + abs(m) + abs(dl_scaled),
            6 + r + R,
            r + u + G + v + R + U + B + V,
            10 + 3 * (r + v + R + V) / 2,
        ]
    )
    err = (h * L).exp() * h * D / (n + 1)
    if not err < tube:
        raise ValueError(float(err))

    def at(t):
        return [(w(t) + sym(err)) * (scale if j >= 5 else 1) for j, w in enumerate(p)]

    return at


def inverse(z, lam, dl):
    G0, a0, d0 = z[0], -32 * z[1], 1024 * lam * z[3]
    B0, b0, D0 = z[5], -32 * z[6], 1024 * (lam * z[8] + dl * z[3])
    assert abs(G0) < 1.25 and abs(a0) < 7 and abs(d0) < 64
    s = sym(mx([abs(B0) / 2, abs(b0) / 10, abs(D0) / 80]) * A(8) / 7)
    G, a, d, h = [A(0, m) for m in (2, 10, 80, 4)]
    B, b, D, H = [s * m for m in (2, 10, 80, 4)]
    span = A(A(1) / 2048, A(1) / 2048)
    for _ in range(12):
        C, c = 6 * G - 2, 6 * B
        inv = 1 / (1 - 2 * C * span)
        iv = 2 * span * c * inv**2
        y = (5 * h + 20) * C + G * h * h
        w = 5 * H * C + (5 * h + 20) * c + B * h * h + 2 * G * h * H
        slope = -y * inv / 4
        ds = -(w * inv + y * iv) / 4
        B, b, D, H = (
            B0 - span * (b * inv + a * iv),
            b0 - span * ((c * a + C * b + D) * inv + (C * a + d) * iv),
            D0
            - span
            * (
                (2 * c + B * h + G * H) * d * inv + (2 * C + G * h) * (D * inv + d * iv)
            ),
            span * ds,
        )
        G, a, d, h = (
            G0 - span * a * inv,
            a0 - span * (C * a + d) * inv,
            d0 - span * (2 * C + G * h) * d * inv,
            -A(10) / 3 + span * slope,
        )
    p = a + 2 * G * (1 - G)
    assert (
        0 < G < 1
        and p > 0
        and d + 2 * (1 - G) * (p - G) > 0
        and abs(a) < 6
        and abs(d) < 50
    )
    hr = -A(10) / 3 + slope / 1024
    return z[4] - z[3] * hr / 32, z[9] - (z[8] * hr + z[3] * ds / 1024) / 32


def initial(g, p, K):
    return p - 2 * g * (1 - g), K / (2 * g * p) - 2 * (1 - g) * (p - g)


def section(center, rad):
    """Bound F at the center and its (p, g, K) partials on the box.

    Inputs use (g, p, K) order. Each tangent column carries a copy of
    the base state, intersected after each step with the center estimate.
    """
    g, p, K = [x + sym(r) for x, r in zip(center, rad)]
    a0, lam = initial(g, p, K)
    dl = [
        -K / (2 * g * p * p) - 2 * (1 - g),
        -K / (2 * g * g * p) + 2 * (p - g) + 2 * (1 - g),
        1 / (2 * g * p),
    ]
    assert 0 < g < 1 and p > 0 and 0 < K < rat(Q(32, 729)) and 0 not in lam
    cols = [
        series(g, a0, lam, A(j == 1), a, dlam)
        for j, (a, dlam) in enumerate(zip([A(1), 4 * g - 2, A(0)], dl))
    ]
    am, lm = initial(*center)
    mid = series(center[0], am, lm, A(0), A(0), A(0))[:5]
    widths = [rad[1], rad[0], rad[2]]
    half = A(1) / 2
    count = 0
    assert cols[0][3] > 0
    for _ in range(1200):
        z = cols[0]
        h = (
            rat(Q(1, 12))
            if abs(float(z[2])) < 4
            else rat(Q(1, 4 * int(abs(float(z[2])) + 1)))
        )
        while True:
            try:
                jets = [advance(c, lam, dlam, h) for c, dlam in zip(cols, dl)]
                base = base_advance(mid, lm, h, 40)
                break
            except ValueError:
                h /= 2
                assert h > 0.000001
        left = z
        cols = [at(1) for at in jets]
        mid = base(1)
        z = []
        for i, y in enumerate(mid):
            v = y + sum((sym(r * c[i + 5]) for r, c in zip(widths, cols)), A(0))
            for c in cols:
                v = v.intersection(c[i])
            z.append(v)
        for c in cols:
            c[:5] = z
        box = jets[0](A(half, half))
        assert box[0] > 0 and box[0] < 1
        last = z[2] < -32
        if last:
            assert left[2] > -32 and box[2] < -15

            def crossing(at):
                x = A(half, half)
                for _ in range(12):
                    m = x.mid()
                    assert 0 <= m <= 1
                    t = at(x)
                    x = x.intersection(
                        m - (at(m)[2] + 32) / (h * (6 * t[0] - 2 - t[2] ** 2 / 2))
                    )
                return at(x)

            z = crossing(jets[0])
            deriv = []
            for at, dlam in zip(jets, dl):
                y = crossing(at)
                f = rhs(y, lam, dlam)
                y[5:] = [t - d * y[7] / f[2] for t, d in zip(y[5:], f[:5])]
                deriv.append(inverse(y, lam, dlam)[1])
            res = inverse(crossing(base) + [A(0)] * 5, lm, A(0))[0]
        else:
            assert z[2] > -32
        assert 0 not in box[3] or 0 not in box[4]
        assert 0 not in z[3]
        count += int((z[3] > 0) != (left[3] > 0))
        if last:
            return res, *deriv, count
    raise ArithmeticError("No crossing")


def verify(j, e):
    vary_g = j < len(CASES)
    n, fixed, center, radius, *_ = (CASES + AXIS_CASES)[j]
    g, d = (center, fixed) if vary_g else (fixed, center)
    g, d = Q(g), Q(d)
    p = 2 * g * (1 - g)
    K = 2 * g * p * (d + 2 * (1 - g) * (p - g))
    r = rat(Q(1, 10**e))
    off = r / 2000
    res, dp, dg, dk, count = section(list(map(rat, [g, p, K])), [off, r, off])
    assert count == n + 1
    gain = (rat(K) + sym(off)) / rat(seed(n))
    ratio = (abs(res) + off * (abs(dg) + abs(dk))) / abs(dp) / r
    a, b, c = rat(g) + sym(off), rat(p) + sym(r), rat(K) + sym(off)
    assert (rat(d) * initial(a, b, c)[1]) > 0
    # Include the earlier a0=0 brackets and check their directions.
    radius = rat(radius)
    G = rat(g) + (sym(radius) if vary_g else 0)
    lam = rat(d) + (0 if vary_g else sym(radius))
    p0 = 2 * G * (1 - G)
    D = lam + 2 * (1 - G) * (p0 - G)
    assert abs(G - rat(g)) < off
    assert abs(p0 - rat(p)) < r
    assert abs(2 * G * p0 * D - rat(K)) < off
    if vary_g:
        slope = 2 - 4 * G
        dD = -2 * (p0 - G) + 2 * (1 - G) * (slope - 1)
        dK = 2 * ((p0 + G * slope) * D + G * p0 * dD)
        assert 0 not in dg + slope * dp + dK * dk
    signs = []
    for x in (
        dg,
        dp,
        dk,
        a * dg + b * dp + 3 * c * dk,
        b * dp + 2 * c * dk,
        b * dp + c * dk,
    ):
        x = x * (-1) ** (n + 1)
        signs.append("+" if x > 0 else "-" if x < 0 else "?")
    assert "".join(signs) == ("--++++" if d > 0 else "++++++")
    print(
        j,
        n,
        e,
        gain.str(9),
        dp.str(5),
        dg.str(5),
        dk.str(5),
        ratio.str(3),
        "".join(signs),
        flush=True,
    )
    assert ratio < 1 and gain < 1 and 0 not in dp


if __name__ == "__main__":
    ctx.prec = 210
    check_germ()
    print("row n e K/K_n F_p F_g F_K ratio I-rays")
    for j, e in enumerate([8, 6, 8, 9, 10, 6, 8, 10, 8, 10]):
        verify(j, e)
