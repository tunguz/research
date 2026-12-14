"""Attached angular and slope counts at order three. See THREE_PATH.md."""

from fractions import Fraction as Q
from math import factorial

from odd_extend_bounds import basis, root, low, up
from odd_extend_jets import P, ONE, ZERO, line, frac, upper_sqrt, pencil
import verify_odd_peaks as shooting

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

l, lam = 6, 42
b = Q(5, 59)
al = (4 + 2 * b) / 3
be = (2 + 4 * b) / 3
e0 = b * lam / al
r0 = al / (b * (lam - 2))
S = Q(".84")
kn = Q("1.283")
R = Q(".034")
K = 200
SIG = Q(".03")
TMIN = Q(".94")
RHO = Q(".029")
rho = Q(".022")
CHART = tuple(
    map(
        Q,
        "1.344 1.166 3.019 3.24 3.56 8.82 3.425 4.425 1.287 .91 .544 9.296 .43 7.355 8.474 .789 5.9 .692".split(),
    )
)
START = tuple(
    map(
        Q,
        "1.48 2.2 95 6.8 22 16 3.8 8.2 1.9 1.4 .017 11 .86 320 320 1.2 24 1.48".split(),
    )
)


def kernels():
    # Mixed resolvents on indices >=2 other than l.
    p, c = basis.diagonal(l)
    assert c * basis.integral(p) == 1
    assert c**2 * basis.integral(basis.square(p)) < kn**2
    assert (
        sum(
            up((Q("1.9") if i <= 201 else Q("12.1")) / abs(lam - i * (i + 1)))
            for i in range(3, 401)
            if i != l
        )
        + Q(".044")
        < S
    )
    assert b == Q(10, 3 * lam - 8) and l * (l + 1) == lam
    assert S == Q(".84") and kn == Q("1.283")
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
        assert mu * t * t < Q(".681") ** 2
        assert mu * r * r < Q(".55") ** 2
        assert abs(r) * l <= Q(".5")
        for j, val in enumerate(
            [r, t, 3 * r0 * t - Q(1, mu - 2), 3 * r0 * t - Q(2, mu - 2)]
        ):
            sums[j] += (2 * i + 1) * val**2
    # |R_i|<=2/i², |T_i|<=140/i⁴, |3r0 T_i-m/(μ_i-2)|<=3/i².
    assert N * N > max(140 * 3 * r0, 2 * lam)
    assert 2 * 140**2 < Q(".681") ** 2 * N**6
    assert 8 < Q(".55") ** 2 * N**2
    assert sums[0] + Q(6, N**2) < Q("1.2") ** 2 / l
    assert sums[1] + Q(140**2, 2 * N**6) < Q(".900") ** 2
    assert sums[2] + Q(27, 2 * N**2) < Q(".638") ** 2
    assert sums[3] + Q(27, 2 * N**2) < Q(".693") ** 2
    assert Q(49, 108) < Q(".674") ** 2
    print("PASS four inverse kernels and derivative bounds")


def exp_low(y):
    return sum(Q(y) ** i / factorial(i) for i in range(40))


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
        size = min(size, Q("2.2"))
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
        N2 = min(N2, up(root(Q("5.22") * Nmax / TMIN) * SIG / R))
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
    F2 = up(rstar * Q(".900") * B1 + J / 2)
    Fs = up(rstar * Q(".900") * B2 + Q("1.2") * J)
    fd = up(rstar * Q(".681") * B2 / low(l) + Q(".55") * J)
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
        return up(Q(".638" if m == 1 else ".693") + 3 * r0 * delta * R * h * Q(".900"))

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
        print("PASS complex chart, R = .034 and angular bound below 200 R²")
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


def initial():
    s = SIG
    cb = (5 + 4 * b) / ((2 + b) * (1 + 2 * b))
    assert 2 < cb < Q("2.2")
    assert Q("2.5") * (1 + b * s * s) < Q("1.6") ** 2
    for sq, bound in [(15, 4), (75, Q("8.8")), (Q("52.5"), Q("7.3"))]:
        assert root(sq) < bound
    assert Q("2.5") * (2 + b) < Q("5.22")
    q, H, T = Q(".96"), Q(".97"), TMIN
    assert s + root(10 * (Q(1, 12) + Q(".4") * b * s)) < q
    assert 1 - q * s > H and (1 - q * s) / (1 + q * s) > T
    z = b * s
    assert 2 / z**2 < exp_low(13)
    assert 12 * z * 14 / H < Q(".45") and 12 * z / H < Q(".032")
    f0 = Q("1.59")
    assert f0**2 > Q("2.5")
    assert f0 * b + 2 * root(2) * (Q(2, 3) * f0 + 4 * al) / H + Q(".45") < 21
    assert Q("7.3") * b + 2 * root(2) * Q("14.6") * b / H + Q(".45") < Q("4.7")
    assert 3 * 21 + 2 * Q("4.7") + Q("7.5") * b * z < Q("72.6")
    assert Q("72.6") * s < Q("2.2") * (1 - Q(".16") * s)
    assert (21 + Q(".032") * Q("2.2")) * s < Q(".64")
    assert (Q("4.7") + Q(".032") * Q("2.2")) * s < Q(".145")
    assert 1 - Q(".64") + Q(".64") ** 2 / 2 - Q(".64") ** 3 / 6 > Q(".5")
    assert 1 / (1 - Q(".145")) < Q("1.2") and Q("1.2") * cb < Q("2.65")
    A = root((1 - b) ** 2 * Q("2.65") + q * q + 2 * q * s) / H
    W = A / (T * low(T))
    F, Fa, Fmax, U, Umax, Z, v, j, g, gd, kap, V, delta, vm, jm, g2, ua, cm = START
    assert root(Q("2.5") / T) * s < F * R and cm >= F
    assert Q("7.3") * s / low(T) < U * R
    assert 4 * s / low(T) < v * R and Q("8.8") * s / low(T) < j * R
    assert Q(".64") < b * Fmax * low(l) * R and Q(".145") < b * Umax * low(l) * R
    assert Q("2.2") < b * min(vm, jm) * low(l) * R
    assert Q("7.5") * b * s**2 < kap * R
    assert q * s < delta * R
    assert W * root(Q(2, 3)) * s < g * R
    assert W * s / low(3) < gd * R and W * s / 2 < g2 * R
    assert Q(35, 6) * A * s / low(T) < V * R
    assert (Q("14.6") + 6 * s) * s < H * T * Z * R
    assert Q("5.22") * s**2 < b * H * T * Q(".5") * (Fa * l * R) ** 2
    assert (2 * Q("7.3") ** 2 + Q(".145") * 6 / b) * s**2 < H * T * (ua * R) ** 2
    # Improvement in the reflection-fixed subspace.
    u6 = (6 + Q("1.4") * R * 16 * R / s**2) * root(13) / (H * T * 39)
    assert 2 / H < 3
    clip = Q("8.8") * b * s * root(13 / T)
    assert clip < 1
    assert (
        root(3 * cb * (1 + clip / (3 * (1 - clip))) / (15 * T)) * s
        + Q(".4") * u6 * s * s
        < RHO
    )
    assert root(cb / T) * Q(".018") < RHO


def ratio_jets(d):
    points = range(1, (d + 1) // 2 + 1)
    values = {x: list(line(3, d, x, ratio=True)) for x in points}
    rows = []
    for k in range(1, d + 1):
        out = ZERO
        basis = ONE
        for x in points:
            y = values[x][k - 1] / x
            out += (y - out(x * x)) / basis(x * x) * basis
            basis *= P([-x * x, 1])
        assert all(x * out(x * x) == values[x][k - 1] for x in points)
        assert 2 * out.degree() + 1 <= k
        rows.append([frac(out[i // 2]) if i % 2 else 0 for i in range(k + 1)])
    return rows


def capture():
    initial()
    row = START
    for _ in range(4):
        row = tuple(min(x, y) for x, y in zip(row, step(row, real=True)))
    assert len(row) == 18 and all(x < y for x, y in zip(row, CHART))
    shooting.ctx.prec = 448
    g, u, a, e = shooting.peak(3)
    B = shooting.B
    P0 = a * u + 2 * g * (1 - g)
    K0 = 2 * g * P0 * (-3 * a**3 * e / 10 + 2 * (1 - g) * (P0 - g))
    lower = Q("0.04276568038184674045188")
    upper = Q("0.04276568038184674045190")
    assert B(lower.numerator) / lower.denominator < K0
    assert K0 < B(upper.numerator) / upper.denominator
    # Lower bound on the necessary mean of any competing peak.
    m = (1 - b) / 3
    seed = m**3 * al**2 * be
    z = Q(".0238")
    loss = (1 - seed / lower) * (1 - 4 * m * b * z**2 / be) / b**2
    assert loss > Q(".00141")
    assert Q("2.2") * z**2 - Q(".00141") / 3 < TMIN * RHO**2
    assert 4 * b * (1 - (1 - b) * z**2) == Q(737117653, 2175625000)
    beta = B(5) / 59
    sig2 = (2 * beta - a) / (2 * beta * (1 - beta))
    assert 0 < sig2 < B(".02031") ** 2
    print(
        "PASS real capture, four passes, peak sigma",
        sig2.sqrt().str(12),
        "and K",
        K0.str(24),
        flush=True,
    )


def jets(rows, ratio):
    assert len(rows) == 36
    x, y = upper_sqrt(3), upper_sqrt(13)
    terms = [
        sum(abs(c) * x**i * y ** (k - i) for i, c in enumerate(row))
        for k, row in enumerate(rows, start=1)
    ]
    price = sum(t * R**i for i, t in enumerate(terms, start=1))
    if ratio:
        assert rows[0][1] == -2 * (1 - b) / 3
        assert Q(22, 7) * CHART[8] * R + price < Q(".174")
        e = Q(".0013")
        tail = 2 * Q(".174") * ((rho + e) / R) ** 37 / e**2
        assert tail + sum(
            i * (i - 1) * t * rho ** (i - 2) for i, t in enumerate(terms, start=1)
        ) < Q(".30")
        assert 2 * (1 - b) / x - Q(".30") * rho > 1
        assert Q(".30") * (Q(".304") + 35 * rho) < 7
        print("PASS ratio Hessian < .30, gradient norm > 1, two extrema per oval")
        return
    assert rows[0][1] == rows[1][1] == 0 and 0 < rows[0][0] * y < Q(".304")
    assert 13 * rows[1][0] < -Q("16.34") and 3 * rows[1][2] < -Q("4.26")
    assert K * R**2 + price < Q(".266")
    q = rho / R
    tail = (
        6
        * K
        * q**35
        * (37**2 / (1 - q) + 74 * q / (1 - q) ** 2 + q * (1 + q) / (1 - q) ** 3)
    )
    drift = tail + sum(
        i * (i - 1) * t * rho ** (i - 2) for i, t in enumerate(terms[2:], start=3)
    )
    assert drift < Q("1.5")
    assert -26 * rows[1][0] - drift > 31 and -6 * rows[1][2] - drift > 7
    assert max(-26 * rows[1][0], -6 * rows[1][2]) + drift < 35
    for r in (rho, RHO):
        remainder = Q(".266") * (r / R) ** 37
        errors = sum(t * r**i for i, t in enumerate(terms[2:], start=3))
        assert Q(".304") ** 2 / 48 - Q("4.26") * r * r + errors + remainder < -Q(
            ".0001"
        )
    print(
        "PASS degree 36 angular Hessian and annular exclusion .022 to .029", flush=True
    )


def main():
    kernels()
    out = step(CHART)
    assert len(out) == len(CHART) == 18 and all(x < y for x, y in zip(out, CHART))
    capture()
    jets(pencil(6, 36), False)
    jets(ratio_jets(36), True)


if __name__ == "__main__":
    main()
