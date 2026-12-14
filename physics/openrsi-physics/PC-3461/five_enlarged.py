"""Rational analytic chart and real capture at order five. See FIVE_ENLARGED.md."""

from fractions import Fraction as Q
from math import factorial

from odd_extend_bounds import basis, root, low, up
from five_path import chart as old_chart

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

l, lam = 8, 72
b = Q(5, 104)
al = (4 + 2 * b) / 3
be = (2 + 4 * b) / 3
e0 = b * lam / al
r0 = al / (b * (lam - 2))
S = Q(".75")
kn = Q("1.326")
R = Q(".045")
K = 120
SIG = Q(".040")
TMIN = Q(".925")
RHO = Q(".037")
SHIFT = Q(1, 10**5)
CHART = tuple(
    map(Q, "1.3 1.2 3.1 3 3.35 10 3.5 4 1.2 .86 .26 8.6 .25 7.8 8.7 .76 7.3 .5".split())
)
START = tuple(
    map(
        Q,
        "1.65 2.4 145 7.7 28 19 4.2 9.2 2 1.5 .015 12 .96 480 480 1.25 26 1.65".split(),
    )
)


def kernels():
    # Mixed resolvents on indices >=2 other than l.
    old_chart()
    assert b == Q(10, 3 * lam - 8) and l * (l + 1) == lam
    assert S == Q(".75") and kn == Q("1.326")
    assert basis.bounds()[201][0] < Q("1.9")
    assert Q(25 * lam, (lam - 1) * (lam + 4)) / b < Q("7.51")
    assert Q(6, 16) < Q(".62") ** 2
    N = 160
    assert 2 * r0 < 1
    sums = [0] * 4
    for i in range(2, N + 1):
        if i == l:
            continue
        mu = i * (i + 1)
        r = Q(1, lam - mu)
        t = r * (lam - 2) / (mu - 2)
        assert mu * t * t < Q(".65") ** 2
        assert mu * r * r < Q(".55") ** 2
        assert abs(r) * l <= Q(".5")
        for j, val in enumerate(
            [r, t, 3 * r0 * t - Q(1, mu - 2), 3 * r0 * t - Q(2, mu - 2)]
        ):
            sums[j] += (2 * i + 1) * val**2
    # |R_i|<=2/i², |T_i|<=140/i⁴, |3r0 T_i-m/(μ_i-2)|<=3/i².
    assert N * N > max(140 * 3 * r0, 2 * lam)
    assert 2 * 140**2 < Q(".65") ** 2 * N**6
    assert 8 < Q(".55") ** 2 * N**2
    assert sums[0] + Q(6, N**2) < Q("1.2") ** 2 / l
    assert sums[1] + Q(140**2, 2 * N**6) < Q(".852") ** 2
    assert sums[2] + Q(27, 2 * N**2) < Q(".559") ** 2
    assert sums[3] + Q(27, 2 * N**2) < Q(".671") ** 2
    assert Q(49, 108) < Q(".674") ** 2
    print("PASS four inverse kernels and derivative bounds")


def exp_low(y):
    return sum(Q(y) ** i / factorial(i) for i in range(40))


def initial():
    s = SIG
    # Shifted means and fluxes.
    cb = (5 + 4 * b) / ((2 + b) * (1 + 2 * b))
    assert Q("2.31") < cb < Q("2.313")
    assert 1 - 1 / (3 * cb) > Q(".85")
    assert Q("2.5") * (1 + b * s * s) < Q("1.6") ** 2
    assert b * SHIFT / low(Q(".85") * SHIFT) < Q(".0002")
    for sq, bound in [(15, 4), (75, Q("8.8")), (Q("52.5"), Q("7.3"))]:
        assert root(sq) + Q(".0002") < bound
    assert Q("2.5") * (2 + b) < Q("5.13")
    assert 2 * be < 6 - 4 * (1 - b) / (3 * al)
    q, H, T = Q(".96"), Q(".96"), TMIN
    assert s + root(10 * (Q(1, 12) + Q(".4") * b * s)) < q
    assert 1 - q * s > H and (1 - q * s) / (1 + q * s) > T
    z = b * s
    assert 2 / z**2 < exp_low(14)
    assert 12 * z * 15 / H < Q(".37") and 12 * z / H < Q(".025")
    f0 = Q("1.59")
    assert f0**2 > Q("2.5")
    assert f0 * b + 2 * root(2) * (Q(2, 3) * f0 + 4 * al) / H + Q(".37") < 20
    assert Q("7.3") * b + 2 * root(2) * Q("14.6") * b / H + Q(".37") < Q("2.8")
    assert 3 * 20 + 2 * Q("2.8") + Q("7.5") * b * z < 66
    assert 66 * s < Q("2.7") * (1 - Q(".125") * s)
    assert (20 + Q(".025") * Q("2.7")) * s < Q(".81")
    assert (Q("2.8") + Q(".025") * Q("2.7")) * s < Q(".12")
    assert 1 - Q(".81") + Q(".81") ** 2 / 2 - Q(".81") ** 3 / 6 > Q(".4")
    c, a = Q("1.13"), Q("1.17")
    assert 1 / (1 - Q(".12")) < a and c * c > a
    assert (
        c * (c * c - a) ** 2 > 3 * a * a * (a - c) * (c - 1) ** 2
        and 4 * c * c > 3 * a * a
    )
    assert c * cb < Q("2.65") and 3 * cb > 6
    # Two-ended phase and real Riccati bounds.
    A = root((1 - b) ** 2 * Q("2.65") + q * q + 2 * q * s) / H
    W = A / (T * low(T))
    F, Fa, Fmax, U, Umax, Z, v, j, g, gd, kap, V, delta, vm, jm, g2, ua, cm = START
    assert root(Q("2.5") / T) * s < F * R and cm >= F
    assert Q("7.3") * s / low(T) < U * R
    assert 4 * s / low(T) < v * R and Q("8.8") * s / low(T) < j * R
    assert Q(".81") < b * Fmax * low(l) * R and Q(".12") < b * Umax * low(l) * R
    assert Q("2.7") < b * min(vm, jm) * low(l) * R
    assert Q("7.5") * b * s**2 < kap * R
    assert q * s < delta * R
    assert W * root(Q(2, 3)) * s < g * R
    assert W * s / low(3) < gd * R and W * s / 2 < g2 * R
    assert Q(35, 6) * A * s / low(T) < V * R
    assert (Q("14.6") + 6 * s) * s < H * T * Z * R
    assert Q("5.13") * s**2 < b * H * T * Q(".4") * (Fa * l * R) ** 2
    assert (2 * Q("7.3") ** 2 + Q(".12") * 6 / b) * s**2 < H * T * (ua * R) ** 2
    print("PASS initial real bounds for sigma <= .040")


def step(row, real=False):
    """One map estimate, or another bound on an existing real fixed point."""

    r = RHO if real else R
    F, Fa, Fmax, U, Umax, Z, v, j, g, gd, kap, V, delta, vm, jm, g2, ua, cm = map(
        Q, row
    )
    assert delta * R < 1
    h = up(1 / (1 - delta * R))
    for m in (1, 2):
        assert abs(3 - m * b * (lam - 2) / al) + 2 * m * b * delta * R / al < 3
    assert 2 < e0 < 3
    size = b * max(Fmax, vm, jm) * root(l) * R
    if real:
        size = min(size, Q("2.7"))
    assert size < 3
    er = up(1 / (1 - size / 3))
    a = up(
        h
        * (
            root((1 - b) ** 2 * F**2 + delta**2 + 2 * (1 - b) * cm * delta)
            + (1 - b) * er * b * F * Fmax * root(l) * R / 2
        )
    )
    if real:
        a = min(
            a,
            up(
                h
                * root(
                    (1 - b) ** 2 * Q("2.65") * (SIG / R) ** 2
                    + delta**2
                    + 2 * delta * SIG**2 / R
                )
                / low(TMIN)
            ),
        )
    assert Q(22, 7) * g * R < Q(".3")
    tmax = up(1 / (1 - Q(22, 7) * g * R))
    td = up(g2 * tmax / low(2))
    N2 = up(er * (Q(2, 3) * F * Fmax + al * v * vm) / 2)
    B1 = up(h * (2 * delta * U + er * (2 * F**2 + al * v**2 + be * j**2) / 2) + g2 * ua)
    B2 = up(
        h
        * (2 * delta * U / low(l) + er * (2 * F * Fmax + al * v * vm + be * j * jm) / 2)
        + gd * Z / low(l)
    )
    if real:
        Nmax = up(er * (Q(2, 3) * Fmax**2 + al * vm**2) / 2)
        Bmax = up(er * (2 * Fmax**2 + al * vm**2 + be * jm**2) / 2)
        N2 = min(N2, up(root(Q("5.13") * Nmax / TMIN) * SIG / R))
        B1 = min(B1, up(h * (2 * delta * U + 6 * (SIG / R) ** 2 / TMIN) + g2 * ua))
        B2 = min(
            B2,
            up(
                h * (2 * delta * U / low(l) + root(6 * Bmax / TMIN) * SIG / R)
                + gd * Z / low(l)
            ),
        )
    # Bounds on the complementary modes, in units of R².
    U2 = up(Q(".674") * B1)
    Us = up(Q(".674") * B2)
    Uz = up(2 * U2 + Q("3.5") * B1)
    J = up(h * (N2 / low(l) + lam * delta * F / l) + g * Fa)
    rstar = up(h * r0)
    F2 = up(rstar * Q(".852") * B1 + J / 2)
    Fs = up(rstar * Q(".852") * B2 + Q("1.2") * J)
    fd = up(rstar * Q(".65") * B2 / low(l) + Q(".55") * J)
    cf = up(
        3 / (l * l * low(2 * l + 1)) * r / R**2
        + (delta / R + (1 + delta * R) * g2 * g2 * Q("1.28")) / (1 - b)
        + Q(".29") * F2
        + Q("1.28") * er * b * F * F / 2
    )
    uerr = up(
        b / al * (er * (Q(2, 3) * F * F + al * v * v) + (1 + delta * R) * g * Fa * l)
    )
    Vout = up(Q(35, 6) * a + Q(35, 4) * g * g2 * R)
    if real:
        Vout = up(Q(35, 6) * a)
    eta = Q(".89" if real else ".95")
    assert V * R * S < eta
    tau = up(V * kn / (1 - V * R * S / eta))
    assert tau * R < 2 * l * (1 - eta)
    deltaout = up(tau / (lam - Q(8, 3) - tau * R))
    Fout = root((r / R) ** 2 + (cf**2 + F2**2) * R**2)
    Faout = root((1 + Q(1, l)) * (r / R) ** 2 + (fd * R) ** 2)
    Fmaxout = up(root(2 + Q(4, l)) * r / R + (cf / low(l) + Fs) * R)
    Uout = up(root((e0 * r / R) ** 2 + (e0 * cf * R) ** 2 + (U2 * R) ** 2) + uerr * R)
    Umaxout = up((root(3) * e0 * r / R + (e0 * cf + 2 * uerr) * R) / low(l) + Us * R)
    Zout = up(root(3) * (e0 * r / R + uerr * R) + Uz * R)
    ul = up(min(root(2 * l + 1) * B1, root(l) * B2) / (lam - 2))

    def M(m):
        return up(Q(".559" if m == 1 else ".671") + 3 * r0 * delta * R * h * Q(".852"))

    def P(m):
        return up(M(m) * B1 + Q("1.5") * J)

    vout = up(
        root(9 * (r / R) ** 2 + ((3 - e0) * cf * R) ** 2 + (P(1) * R) ** 2)
        + (uerr + ul) * R
    )
    jout = up(
        root(9 * (r / R) ** 2 + ((2 * e0 - 3) * cf * R) ** 2 + (P(2) * R) ** 2)
        + 2 * (uerr + ul) * R
        + kap
    )
    cmout = up(cf * R)
    uaout = up(root(2) * (e0 * r / R + uerr * R) + Q(".62") * B2 * root(l) * R)

    def Ps(m):
        q = up(abs(3 - m * b * (lam - 2) / al) + 2 * m * b * delta * R / al)
        diag = root(9 * (2 + Q(1, l)) + Q(3, l) * q * q)
        return up(
            diag * r / R
            + (abs(3 - m * e0) * cf + 2 * m * uerr + m * ul * root(2 * l + 1))
            * R
            / low(l)
            + (M(m) * B2 + 3 * Q("1.2") * J) * R
        )

    vmout = Ps(1)
    jmout = up(Ps(2) + kap / low(l))
    g2out = up((a + g * g2 * R) / 2)
    gdout = up((a + g * g2 * R) / low(3))
    gout = up(gdout * root(2))
    if real:
        kapout = kap
    else:
        assert Fout < F and Fmaxout < Fmax
        mean = up(cf + td * F + tmax * er * b * F * F / 2)
        Kout = up(Q("7.51") * mean + tmax * er * (3 * F**2 + 2 * v**2 + j**2) / 2)
        kapout = up(b * Kout * R)
        assert Kout < K and kapout < kap
        print("PASS complex chart, R = .045 and angular bound below 120 R²")
    return [
        Fout,
        Faout,
        Fmaxout,
        Uout,
        Umaxout,
        Zout,
        vout,
        jout,
        gout,
        gdout,
        kapout,
        Vout,
        deltaout,
        vmout,
        jmout,
        g2out,
        uaout,
        cmout,
    ]


def main():
    kernels()
    output = step(CHART)
    assert len(CHART) == len(output) == 18
    assert all(x < y for x, y in zip(output, CHART))
    initial()
    row = START
    for i in range(1, 13):
        assert len(row) == len(CHART) == 18
        row = tuple(min(x, y) for x, y in zip(row, step(row, real=True)))
        if all(x < y for x, y in zip(row, CHART)):
            print("PASS real capture after", i, "passes, upper bounds times 10000")
            print([1 + int(x * 10000) for x in row])
            return
    raise AssertionError(row)


if __name__ == "__main__":
    main()
