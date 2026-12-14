"""Order-three enlarged chart, capture and exclusion. See THREE_ENLARGED.md."""

from fractions import Fraction as Q
from math import factorial

from odd_extend_bounds import low, up, root, basis
from odd_extend_jets import pencil, upper_sqrt
from three_path import S, b, al, be, e0, r0, l, lam, kn, rho, kernels

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

R = Q(".056")
K = 120
RHO = Q(".049")
SIG = Q(".055")
E_NORM = Q(".045")
TMIN = Q(".89")
SHIFT = Q(".0001")
CHART = tuple(
    map(
        Q,
        "1.272 1.144 2.843 3.127 3.943 11.228 3.446 4.409 1.005 .711 .508 7.266 .276 6.907 8.236 .616 7.145 .53 .579".split(),
    )
)
START = tuple(
    map(
        Q,
        "1.6 3.7 110 7.8 27 21 4.3 9.4 2.2 1.56 .04 13.5 1 380 380 1.36 35 1.6 1.6".split(),
    )
)


def mixed():
    kernels()
    assert r0 == Q(".41")
    N = 512
    sums = [0, 0, 0]
    for i in range(2, N + 1):
        if i == l:
            continue
        mu = i * (i + 1)
        z = Q(1, lam - mu)
        t = (lam - 2) * z / (mu - 2)
        a = r0 * t - z
        assert mu * a * a < Q(".38") ** 2
        for j, c in enumerate([a, 3 * a - 1 / Q(mu - 2), 3 * a - 2 / Q(mu - 2)]):
            sums[j] += (2 * i + 1) * c * c
    assert N * N > max(140 * 3 * r0, 2 * lam)
    assert 18 < Q(".38") ** 2 * N**2
    for v, g, t in zip(sums, [3, 9, 9], map(Q, (".349", ".826", "1.079"))):
        assert v + Q(3 * g * g, 2 * N**2) < t * t
    assert Q(".349") < r0 * Q(".9")
    assert Q(".38") < r0 * Q(".681") + Q(".11")
    pol, scale = basis.diagonal(l)
    assert scale * basis.sup_bound(pol, l) < 3
    print("PASS three mixed multipliers and reference mode sup square < 3")
    assert Q(32, 3) / Q("3.14") ** 2 < Q("1.05") ** 2


def step(row, real=False):
    F, Fa, Fm, U, Um, Uz, v, j, g, gd, kap, V, delta, vm, jm, g2, ua, cm, P = row
    h = up(1 / (1 - delta * R))
    mf = b * Fm * root(l) * R
    assert mf < 2
    r = Q(1) if not real else min(F, up(E_NORM / low(TMIN) / R / (1 - mf / 2)))
    size = b * max(Fm, vm, jm) * root(l) * R
    if real:
        er = Q(9) if size >= 3 else min(Q(9), up(1 / (1 - size / 3)))
    else:
        assert size < 3
        er = up(1 / (1 - size / 3))
    ef = up(1 / (1 - mf / 3))
    a = up(
        Q("1.05")
        * (1 - b)
        * h
        * (root(P**2 + r**2) + b * ef * F * Fm * root(l) * R / 2)
        + Q("1.28") * g * g2 * R
    )
    N1 = up(er * (Q(2, 3) * F**2 + al * v**2) / 2)
    N2 = up(er * (Q(2, 3) * F * Fm + al * v * vm) / 2)
    B1 = up(h * (2 * delta * U + er * (2 * F**2 + al * v**2 + be * j**2) / 2) + g2 * ua)
    B2 = up(
        h * (2 * delta * U / low(l) + er * (2 * F * Fm + al * v * vm + be * j * jm) / 2)
        + gd * Uz / low(l)
    )
    if real:
        W = (SIG / R) ** 2 / TMIN
        N1 = min(N1, up(Q("5.22") * W))
        N2 = min(N2, root(er / 2 * (Q(2, 3) * Fm**2 + al * vm**2) * N1))
        B1 = min(B1, up(h * (2 * delta * U + 6 * W) + g2 * ua))
        B2 = min(
            B2,
            up(
                h
                * (
                    2 * delta * U / low(l)
                    + root(6 * W * er / 2 * (2 * Fm**2 + al * vm**2 + be * jm**2))
                )
                + gd * Uz / low(l)
            ),
        )
        a = min(
            a,
            up(
                h
                * root(
                    (
                        (1 - b) ** 2 * Q("3.41") * (SIG / R) ** 2
                        + delta**2
                        + 2 * delta * SIG**2 / R
                    )
                    / TMIN
                )
            ),
        )
    U2 = up(Q(".674") * B1)
    Us = up(Q(".674") * B2)
    Uzz = up(2 * U2 + Q("3.5") * B1)
    J = up(h * lam * delta * P / l + g * Fa)
    if real:
        J = up(J + h * N2 / low(l))
    rs = r0 * h
    P2 = up(rs * Q(".900") * B1 + J / 2)
    Ps = up(rs * Q(".900") * B2 + Q("1.2") * J)
    Pd = up(
        (rs * Q(".681") * B2 + (0 if real else Q(".11") * h * N2)) / low(l)
        + Q(".55") * J
    )
    cf = up(
        3 / (l * l * low(13)) * r / R
        + (delta / R + (1 + delta * R) * Q("1.28") * g2 * g2) / (1 - b)
        + Q(".29") * P2
        + Q("1.28") * ef * b * F * F / 2
    )
    ue = up(b / al * (2 * N1 + (1 + delta * R) * g * Fa * l))
    VV = up(Q(35, 6) * a + Q(35, 4) * g * g2 * R)
    eta = Q(".84" if real else ".91")
    assert V * S * R < eta
    tau = up(kn * V + Q(".25") * V * V * R / (eta - S * V * R))
    assert tau * R < 2 * l * (1 - eta)
    dt = up(tau / (lam - Q(8, 3) - tau * R))
    Fout = root(r * r + (cf**2 + P2**2) * R * R)
    Faout = root((1 + Q(1, l)) * r * r + (Pd * R) ** 2)
    Fmo = up(root(2 + Q(4, l)) * r + (cf / low(l) + Ps) * R)
    Uo = up(root((e0 * r) ** 2 + (e0 * cf * R) ** 2 + (U2 * R) ** 2) + ue * R)
    Umo = up((root(3) * e0 * r + (e0 * cf + 2 * ue) * R) / low(l) + Us * R)
    Uzo = up(root(3) * (e0 * r + ue * R) + Uzz * R)
    ul = up(min(root(13) * B1, root(l) * B2) / (lam - 2))
    assert b * (lam - 2 + 2 * delta * R) / al < e0

    def H(m):
        q = abs(3 - m * b * (lam - 2) / al) + 2 * m * b * delta * R / al
        assert q < 3
        k0 = Q(".638" if m == 1 else ".693")
        M = k0 + 3 * r0 * delta * R * h * Q(".9")
        diff = 0 if real else Q(".826" if m == 1 else "1.079") - k0
        Pp = up(M * B1 + diff * h * N1 + Q("1.5") * J)
        v = up(
            root(9 * r * r + ((3 - m * e0) * cf * R) ** 2 + (Pp * R) ** 2)
            + m * (ue + ul) * R
        )
        vs = up(
            root(9 * (2 + Q(1, l)) + Q(3, l) * q * q) * r
            + (abs(3 - m * e0) * cf + 2 * m * ue + m * ul * root(13)) * R / low(l)
            + (M * B2 + Q("3.6") * J + diff * h * N2) * R
        )
        return v, vs

    vo, vmo = H(1)
    jo, jmo = H(2)
    jo += kap
    jmo += kap / low(l)
    uao = up(root(2) * (e0 * r + ue * R) + Q(".62") * B2 * root(l) * R)
    gg = a + g * g2 * R
    go = up(gg * root(Q(2, 3)))
    gdo = up(gg / low(3))
    g2o = up(gg / 2)
    if real:
        ko = kap
    else:
        assert Q(22, 7) * g * R < Q(".30")
        tmax = up(1 / (1 - Q(22, 7) * g * R))
        td = up(g2 * tmax / low(2))
        kstar = up(
            Q("7.51") * (cf + td * F + tmax * er * b * F**2 / 2)
            + tmax * er * (3 * F * F + 2 * v * v + j * j) / 2
        )
        assert kstar < K
        ko = up(b * R * kstar)
    return tuple(
        map(
            up,
            [
                Fout,
                Faout,
                Fmo,
                Uo,
                Umo,
                Uzo,
                vo,
                jo,
                go,
                gdo,
                ko,
                VV,
                dt,
                vmo,
                jmo,
                g2o,
                uao,
                cf * R,
                P2 * R,
            ],
        )
    )


def exp_bounds(x):
    assert 0 < x < 40
    lo = sum(x**i / factorial(i) for i in range(40))
    return lo, lo + x**40 / factorial(40) / (1 - x / 41)


def initial():
    s = SIG
    cb = (5 + 4 * b) / ((2 + b) * (1 + 2 * b))
    assert 2 < cb < Q("2.2")
    assert 1 - 1 / (3 * cb) > Q(".83")
    eps = b * b * SHIFT
    assert 1 / (1 - eps / 3) - 1 < eps / 2
    assert 1 / (1 - eps) - 1 < 2 * eps
    assert 1 + 4 * (1 - b) * b * SHIFT / (3 * be) < 3
    assert 3 * cb > 6
    assert b * SHIFT / low(Q(".83") * SHIFT) < Q(".001")
    for j, u in [(15, 4), (75, Q("8.8")), (Q("52.5"), Q("7.3"))]:
        assert root(j) + Q(".001") < u
    assert cb * (1 + b * s * s) < Q("1.6") ** 2
    assert Q("2.5") * (2 + b) < Q("5.22")
    assert 2 * be < 6 - 4 * (1 - b) / (3 * al) < 6
    q, H, T = Q(".90"), Q(".95"), TMIN
    assert (1 - b) * (s + root(4 * cb * (Q(1, 12) + Q(".4") * b * s))) < q
    assert 1 - q * s > H and (1 - q * s) / (1 + q * s) > T
    z = b * s
    assert 2 / z**2 < exp_bounds(Q(12))[0]
    assert 12 * z * 13 / H < Q(".77") and 12 * z / H < Q(".06")
    f0 = Q("1.49")
    assert f0**2 > cb
    assert f0 * b + 2 * root(2) * (Q(2, 3) * f0 + 4 * al) / H + Q(".77") < Q("20.8")
    assert Q("7.3") * b + 2 * root(2) * Q("14.6") * b / H + Q(".77") < Q("5.1")
    assert 3 * Q("20.8") + 2 * Q("5.1") + Q("7.5") * b * z < Q("72.7")
    M = Q("4.25")
    assert Q("72.7") * s < M * (1 - Q(".3") * s)
    assert (Q("20.8") + Q(".06") * M) * s < Q("1.18")
    assert (Q("5.1") + Q(".06") * M) * s < Q(".305")
    assert exp_bounds(Q("1.18"))[1] * Q(".30") < 1
    assert exp_bounds(Q(".305"))[1] < Q("1.45")
    assert Q("1.45") * cb < Q("3.41")
    assert 2 * (exp_bounds(M)[1] - 1 - M) < 9 * M * M
    A = root((1 - b) ** 2 * Q("3.41") + q * q + 2 * q * s) / H
    W = A / (T * low(T))
    F, Fa, Fm, U, Um, Uz, v, j, g, gd, kap, V, delta, vm, jm, g2, ua, cm, P = START
    assert root(cb / T) * s < F * R and F <= min(cm, P)
    assert Q("7.3") * s / low(T) < U * R
    assert 4 * s / low(T) < v * R and Q("8.8") * s / low(T) < j * R
    assert Q("1.18") < b * Fm * low(l) * R and Q(".305") < b * Um * low(l) * R
    assert M < b * min(vm, jm) * low(l) * R
    assert Q("7.5") * b * s**2 < kap * R
    assert q * s < delta * R
    assert W * root(Q(2, 3)) * s < g * R
    assert W * s / low(3) < gd * R and W * s / 2 < g2 * R
    assert Q(35, 6) * A * s / low(T) < V * R
    assert (Q("14.6") + 6 * s) * s < H * T * Uz * R
    assert Q("5.22") * s**2 < b * H * T * Q(".30") * (Fa * l * R) ** 2
    assert (2 * Q("7.3") ** 2 + Q(".305") * 6 / b) * s**2 < H * T * (ua * R) ** 2
    print("PASS initial real bounds with shift up to .0001 and sigma <= .055")


def capture():
    initial()
    trial = step(CHART)
    assert len(trial) == len(CHART) == 19 and all(x < y for x, y in zip(trial, CHART))
    print("PASS complex chart, R=.056 and angular bound <120 R²")
    row = START
    for _ in range(24):
        row = tuple(min(x, y) for x, y in zip(row, step(row, True)))
    assert len(row) == 19 and all(x < y for x, y in zip(row, CHART))
    rad = up(E_NORM / low(TMIN) / (1 - b * root(l) * R * row[2] / 2))
    assert rad < RHO < R
    print("PASS capture after 24 passes, parameter radius <", rad)
    print("Final factors rounded up in thousandths", [1 + int(x * 1000) for x in row])


def annulus(rows):
    assert len(rows) == 36 and rho == Q(".022")
    x, y = upper_sqrt(3), upper_sqrt(13)
    terms = [
        sum(abs(c) * x**i * y ** (k - i) for i, c in enumerate(row))
        for k, row in enumerate(rows, 1)
    ]
    assert rows[0][1] == rows[1][1] == 0 and 0 < rows[0][0] * y < Q(".304")
    assert 13 * rows[1][0] < -Q("16.34") and 3 * rows[1][2] < -Q("4.26")
    assert sum(t * R ** (k - 3) for k, t in enumerate(terms[2:], 3)) < 2
    assert sum(t * R**k for k, t in enumerate(terms, 1)) < Q(".082")
    assert K * R**2 + Q(".082") < Q(".49")
    for r in (rho, RHO):
        err = sum(t * r**k for k, t in enumerate(terms[2:], 3))
        tail = Q(".49") * (r / R) ** 37
        assert Q(".304") ** 2 / 48 - Q("4.26") * r**2 + err + tail < -SHIFT
    print("PASS exclusion over .022 <= radius <= .049, angular log shift .0001 b²")


if __name__ == "__main__":
    mixed()
    capture()
    annulus(pencil(l, 36))
