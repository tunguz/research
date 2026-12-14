"""Finite, outward-rounded rational estimates in ODD_EXTEND.md."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt

import verify_basis_moments as moments
import verify_basis_norms as basis
import verify_legendre_sums as leg
from verify_quartic import terms

if not __debug__:
    raise RuntimeError("Enable assertions.")


def up(x):
    x = Q(x)
    return Q(x.numerator * 10**12 // x.denominator + 1, 10**12)


def root(x):
    x = Q(x)
    return Q(isqrt(x.numerator * 10**24 // x.denominator) + 1, 10**12)


def low(x):
    return root(x) - Q(1, 10**12)


R = Q(".019")
WIDTH = Q(1, 10**9)
FIRST = 16
LAST = 199


def c_upper(l):
    if l % 2:
        return Q(0)
    lam = l * (l + 1)
    return up(
        Q(
            (13 * lam - 8) * (2 * l + 1) * comb(l, l // 2) ** 3,
            (lam - 2) * (3 * lam - 8) * (3 * l + 1) * comb(3 * l, 3 * l // 2),
        )
        * root(2 * l + 1)
    )


@lru_cache(None)
def legendre(l):
    # Same sums as verify_legendre_sums, suppressing the resonant index.
    assert leg.N >= 2 * l
    lam = l * (l + 1)
    err = der = energy = rho = rho2 = 0
    for i, mu, n, d in leg.COEFFS:
        if i == l:
            err += leg.up(n, d)
            continue
        gap = abs(lam - mu)
        err += leg.up(n * mu, d * gap)
        der += leg.up(n * lam * (2 * i + 1), 2 * d * gap)
        energy += leg.up(mu * (n * lam) ** 2, (2 * i + 1) * (d * gap) ** 2)
        rho += leg.up(2 * i + 1, gap**2)
        rho2 += leg.up(4 * (2 * i + 1), gap**2 * (2 * mu - 5) ** 2)
    N = leg.N
    err = up(Q(err, leg.SCALE) + Q(2, N))
    assert err < 2 * (4 / Q(22, 7) - 1)
    der = up(Q(der, leg.SCALE) + Q(2 * l * l, N**2))
    energy = up(Q(energy, leg.SCALE) + Q(3 * l**4, N**6))
    b = Q(10, 3 * lam - 8)
    c = up(der * b * root(Q(5, 2)) * Q(".54"))
    wt = up(((c + root(c * c + 4 * energy)) / 2) ** 2)
    assert wt > energy and (wt - energy) ** 2 > c * c * wt
    return (
        err,
        wt,
        root(Q(rho, leg.SCALE) + Q(3, 2 * N * N)),
        root(Q(rho2, leg.SCALE) + Q(1, 2 * N**6)),
    )


@lru_cache(None)
def kernel(l, k, ki):
    # The diagonal pairing uses B-B_mean in the f Taylor error,
    # and its complementary projection on all inverse terms.
    if l >= 40:
        _, _, s, t = legendre(l)
        P = Q(35, 6) * k
        return (
            Q(35, 6),
            up(Q(35, 2) * ki + Q(35, 6)),
            up(P * s),
            up(P * t),
            up(P / (2 * l)),
        )
    lam = l * (l + 1)
    poly, s = moments.expand(l)
    left, right = [s * c for c in moments.PI4]
    c = max(abs(left), abs(right))
    m = max(abs(poly[0] + left), abs(poly[0] + right))
    N = 512
    bs, rs, r2s, rq = [
        c * 3 / (2 * N),
        c * 2 / (3 * N**3),
        c * 2 / (5 * N**5),
        c * c / (2 * N**8),
    ]
    for i in range(2, N + 1, 2):
        mu = i * (i + 1)
        u = poly[i] if i < len(poly) else 0
        a = up(max(abs(u + left * moments.h(i)), abs(u + right * moments.h(i))))
        bs += a
        if i == l:
            continue
        v = up(a / abs(lam - mu))
        rs += v
        r2s += up(v / (mu - Q(5, 2)))
        rq += up(v * v / (2 * i + 1))
    return up(m), up(bs), up(rs), up(r2s), root(rq)


def projected_bounds(l, test, extra, entropy):
    """Solve the two projection inequalities retaining the additive error."""
    coeff = c_upper(l)
    half = up(coeff * root(entropy / 15) / 2)
    sigma = up((half + root(half**2 + test * extra)) / test)
    radius = root(entropy * extra / (3 * test) + (entropy * coeff / (12 * test)) ** 2)
    return sigma, radius


def spectral(l, s0, s, k, ki, *, shift=None):
    # Default: sigma >= .0003 and r/sigma <= 4e-6 in ODD_EXTEND.md.
    # FINITE_WIDE.md: T/b = sigma² - shift, sigma >= sqrt(shift).
    offset = WIDTH if shift is None else shift
    price = Q(".000004") if shift is None else up(shift / s0)
    lam = l * (l + 1)
    b = Q(10, 3 * lam - 8)
    al = (4 + 2 * b) / 3
    E = Q(3 * lam - 8, 3)
    h0 = (
        Q(".85")
        if l < 21
        else Q(".904")
        if l < 29
        else Q(".93")
        if l < 39
        else Q(".952")
    )
    f = root(Q("2.5"))
    hx = root(10 * (Q(1, 12) + Q("1.6") * b * s / 4))
    q = up((1 - b) * (s + hx))
    lo = 1 - q * s
    h = max(h0, lo)
    assert lo > 0
    err, wt, _, _ = legendre(l)
    hl = up(abs(moments.h(l)) / low(2 * l + 1)) if l % 2 == 0 else 0
    N = Q("5.04")
    dp = 1 - up(b * Q("2.5") + ((1 + err) * N + q * root(wt * N / (lo * b))) / lam)
    assert dp > 0
    dc = up((1 - b) * (hl * f + price))
    dlow = (1 - b) * dp * s0 - dc
    if dlow * s0 > 1 - h:
        return "shift", None
    high = 1 + dc * s
    t0 = lo / high
    G = E * (dlow * s0 if dlow >= 0 else -dc * s)
    assert G > -2 * l
    S = sum(up(1 / (G + i * (2 * l + 1 - i))) for i in range(1, l - 2))
    T = q
    for _ in range(4):
        t = min(T, up((1 - h) / s0)) if s0 else T
        c = max(0, s0 * s0 - offset) / s
        aa = up(
            (1 - b) ** 2 * Q("2.625")
            + max(dc * dc + 2 * dc * s, t * t - 2 * (1 - b) * c * t)
        )
        A = up(root(aa) / h)
        M = up(Q(35, 6) * k * root(aa / (lo * h)))
        if l < 18 and _ == 0 and G > 0 and M * s * (S + 1 / G) >= 1:
            inv = [up(1 / (G + i * (2 * l + 1 - i))) for i in reversed(range(l - 2))]
            z = (M * s / k) ** 4 * sum(
                c * inv[i] * inv[j] * inv[t] * inv[r] for i, j, t, r, c in terms(l)
            )
            if z < 1:
                return "quartic", None
        assert M * s * S < 1, (l, s, float(M * s * S))
        T = min(t, up(M / E / (1 - M * s * S)))
        if dlow > T:
            return "gap", None
        if _ < 3:
            h = max(h, 1 - T * s)
    hi = up((1 + hx * s) / h)
    W = up(A * root(hi) / t0)
    w = up(W * root(Q(2, 3)))
    d = max(T, dc)
    tx = up((q + d) / h)
    Zc = up(
        tx * root(Q("3.1") * N / (lo * b * t0**3))
        + Q("2.5") * (1 + 1 / t0) * b * root(2 * l + 1)
    )
    d0 = dp - hl * Zc
    J = 16 + 6 * s
    Du = up((6 + J * W / low(3)) / (t0 * h))
    bm, bs, r1, r2, r0 = kernel(l, k, ki)
    fg = up(w * root((r0 * r0 + r1 * r1 * Q("1.6") * b * s / t0) * N * b / (t0 * h)))
    B = up(
        bs * Q("2.5") * b / t0
        + al * r2 * Du / (h * b)
        + r1 * N / (t0 * h)
        + r0 * lam * f * d / (low(t0) * h)
        + fg / b
    )
    cmean = up(bm * (1 + tx * Q("1.6") / t0))
    C = up(high * Q(35, 4) * w * w)
    if shift is not None and l == 16:
        # Weighted Gram estimate of EVEN_BANDS.md, last diagonal only.
        n = l - 3
        inv = [up(1 / (G + i * (2 * l + 1 - i))) for i in reversed(range(1, n + 1))]
        gram = root(
            sum(
                c * inv[i] * inv[j] / 6
                for i, j, u, v, c in terms(l)
                if j < n and u == v == n
            )
        )
        loss = up(high * (M / k) ** 2 * gram / (1 - M * s * S))
    else:
        loss = up(high * M * M * S / (1 - M * s * S))
    assert d0 > 0
    test = (1 - bm / E) * d0 - (B + cmean + C + loss) / (E * (1 - b))
    test = 1 - up(1 - test)
    assert test > 0, (l, s, float(test))
    if shift is not None:
        # Retain the additive term in the diagonal comparison.
        C1 = c_upper(l)
        extra = (1 + bm / E) * shift
        if test * s0**2 > C1 * f * s0 / low(t0) + extra:
            return "diagonal", None
        assert s <= Q(".02")
        assert t0 > Q(".980") and f / low(t0) < Q("1.6")
        assert 9 * b * s * root(2 * l + 4) < Q(".014")
        assert J <= Q("16.2") and Du * root(2 * l + 1) / (lam - 3) < Q(".65")
        sig, rad = projected_bounds(l, test, extra, Q("8.2"))
        if sig < s0:
            return "projected", None
        return "retain", (sig, rad, test)
    if test * s0 > c_upper(l) * f / low(t0) + (1 + bm / E) * Q(".000004"):
        return "diagonal", None
    assert s <= Q(".02"), (l, s, float(test))
    # On the retained slab, entropy projection yields 3(s_1^2+Z^2)+12 Z^2 <= 8.2 sigma^2.
    assert t0 > Q(".980") and f / low(t0) < Q("1.6")
    assert 9 * b * s * root(2 * l + 4) < Q(".014")
    assert J <= Q("16.2") and Du * root(2 * l + 1) / (lam - 3) < Q(".65")
    assert (1 + bm / E) * WIDTH / Q(".0004") ** 2 < Q(".0065")
    assert test > Q(".0065")
    size = up(c_upper(l) / (test - Q(".0065")))
    sig = max(Q(".0004"), up(size * root(Q("8.2") / 15)))
    rad = max(Q(".00067"), up(size * Q("8.2") / 12))
    return "retain", (sig, rad, test)


def confinement(l, table):
    b = Q(10, 3 * l * (l + 1) - 8)
    m = (1 - b) / 3
    assert b < Q(".0124") and l * l * b > 3
    seed = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    floor = (
        Q(".0438633")
        if l < 21
        else Q(".04388705")
        if l < 29
        else Q(".04389325")
        if l < 39
        else Q(".04389495")
    )
    assert Q(10, 3 * (l + 1) * (l + 2) - 8) < b
    assert seed * (1 - WIDTH * b * b) > floor
    assert Q(".05127") < Q("1.08") * 2 * m**3 * (1 - m)
    kept = []
    for i in range(54):
        if l == 16 and i == 1:
            continue
        reason, row = spectral(
            l, Q(i, 100), Q(2 if l == 16 and i == 0 else i + 1, 100), *table[l]
        )
        if row:
            kept.append(row)
    assert len(kept) == 1
    assert kept[0][0] < Q(".0058")
    return kept[0]


def chart(l):
    # Orders 7, 9 and 11 have their own verified input constants.
    R = Q({10: ".034", 12: ".030", 14: ".023"}.get(l, ".019"))
    kn = Q({10: "1.364", 12: "1.397", 14: "1.426"}.get(l, "1.9"))
    lam = l * (l + 1)
    b = Q(10, 3 * lam - 8)
    F, U, Fmax, Umax, Z, v, j, g, gd, kap, V = map(
        Q,
        ("1.17", "3", "2.35", "1.9", "6.5", "3.65", "4", "1.04", ".75", ".031", "7.6"),
    )
    if l == 14:
        Fmax, Umax, Z, j, g, kap, V = map(
            Q, ("2.5", "2.1", "7", "4.25", "1.06", ".046", "7.75")
        )
    if l == 12:
        Fmax, U, Umax, Z, v, j, g, gd, kap, V = map(
            Q,
            (
                "3",
                "2.78",
                "2.85",
                "8.65",
                "4.05",
                "4.8",
                "1.04",
                ".745",
                ".074",
                "7.57",
            ),
        )
    if l == 10:
        F, Fmax, U, Umax, Z, v, j, g, gd, kap, V = map(
            Q,
            (
                "1.185",
                "3.03",
                "2.775",
                "3.15",
                "8.82",
                "3.8",
                "4.4",
                "1.085",
                ".77",
                ".121",
                "7.88",
            ),
        )
    if l in (10, 12, 14):
        p, c = basis.diagonal(l)
        assert c * basis.integral(p) == 1
        assert c**2 * basis.integral(basis.square(p)) < kn**2
    S = sum(
        up((Q("1.9") if i <= 201 else Q("12.1")) / abs(lam - i * (i + 1)))
        for i in range(3, 401)
        if i != l
    ) + Q(".044")
    den = Q(".95") - V * R * S
    assert S < Q({10: ".667", 12: ".605", 14: ".65"}.get(l, ".52")) and den > 0
    tau = up(V * kn * (1 + V * R * S / den))
    delta = up(tau / (lam - Q(8, 3) - tau * R))
    h = up(1 / (1 - delta * R))
    er = up(1 / (1 - b * (3 * Fmax + 2 * Umax + kap) * root(l) * R))
    if l in (10, 12):
        er = up(1 / (1 - b * (3 * Fmax + 2 * Umax + kap) * root(l) * R / 3))
    assert er > 1 and h > 1
    al = (4 + 2 * b) / 3
    be = (2 + 4 * b) / 3
    if l in (10, 12):
        ef = up(1 / (1 - b * Fmax * root(l) * R / 2))
        a = up(h * ((1 - b) * ef * F + delta))
    else:
        a = up(h * (er * F + delta))
    assert tau * R < Q(l, 10)
    assert Q(2, 3) * (a + g * g * R) ** 2 < g * g and (a + g * g * R) ** 2 < 3 * gd * gd
    assert Q(35, 6) * a + Q(35, 4) * g * g * R < V
    assert Q(22, 7) * g * R < Q(".14" if l == 10 else ".1")
    tmax = up(1 / (1 - Q(22, 7) * g * R))
    td = up(g * tmax / low(2))
    N2 = up(er * (Q(2, 3) * F * Fmax + al * v * (Umax + 3 * Fmax)) / 2)
    B1 = up(
        h * (2 * delta * U + er * (2 * F * F + al * v * v + be * j * j) / 2) + gd * Z
    )
    B2 = up(
        h
        * (
            2 * delta * U / low(l)
            + er
            * (
                2 * F * Fmax
                + al * v * (Umax + 3 * Fmax)
                + be * j * (3 * Fmax + 2 * Umax + kap)
            )
            / 2
        )
        + gd * Z / low(l)
    )
    inv = Q(".674" if l in (10, 12) else ".75")
    U2 = inv * B1
    Us = inv * B2
    Uz = 2 * U2 + Q("3.5") * B1
    J = up(h * (N2 / low(l) + lam * delta * F / l) + g * F)
    r = up(h * al / (b * (lam - 2)))
    assert r < Q(".41")
    F2 = up(r * (U2 + B2 / (2 * low(l))) + J / 2)
    Fs = up(
        r * (Us + root(2 * l + 1) * B2 / (lam - 2) + Q("1.3") * B2 / low(l))
        + Q("1.3") * J
    )
    Fa = up(r * Q("1.17") * B2 / low(l) + Q(".55") * J)
    for i in (l - 1, l + 1):
        assert i * (i + 1) < Q(".55") ** 2 * (lam - i * (i + 1)) ** 2
    moment = Q(".00331") if l == 12 else 3 / (l * l * low(2 * l + 1))
    if l == 10:
        moment = Q(".0052")
        F2 = up(r * Q(".82") * B1 + J / 2)
        Fs = up(r * Q(".82") * B2 + Q("1.3") * J)
        Fa = up(r * Q(".64") * B2 / low(l) + Q(".55") * J)
    cf = up(
        moment / R
        + (delta / R + (1 + delta * R) * g * g * Q("1.28")) / (1 - b)
        + Q(".29") * F2
        + Q("1.28") * er * b * F * F / 2
    )
    e0 = b * lam / al
    assert 2 < e0 < 3
    uerr = up(b / al * (N2 * root(l) + h * g * F * l))
    if l == 10:
        uerr = up(b / al * (er * (Q(2, 3) * F**2 + al * v**2) + h * g * F * l))
    assert 1 + (cf * cf + F2 * F2) * R**2 < F * F
    assert 1 + Q(1, l) + (Fa * R) ** 2 < F * F
    assert root(2 + Q(4, l)) + (cf / low(l) + Fs) * R < Fmax
    assert root(e0**2 + (e0 * cf * R) ** 2 + (U2 * R) ** 2) + uerr * R < U
    assert (root(3) * e0 + (e0 * cf + 2 * uerr) * R) / low(l) + Us * R < Umax
    assert root(3) * (e0 + uerr * R) + Uz * R < Z
    if l == 10:
        # Remove the resonant part of U before using orthogonality.
        cost = min(root(2 * l + 1) * B1, root(l) * B2) / (lam - 2)
        base = 3 * al / (b * (lam - 2))
        unit_err = base * delta * R * h
        common_part = 3 * r * B2 / (2 * low(l)) + Q("1.5") * J
        vperp = (abs(1 - base) + unit_err) * U2 + common_part
        jperp = (abs(2 - base) + unit_err) * U2 + common_part
        assert (
            root(9 + ((3 - e0) * cf * R) ** 2 + (vperp * R) ** 2) + (uerr + cost) * R
            < v
        )
        assert (
            root(9 + ((2 * e0 - 3) * cf * R) ** 2 + (jperp * R) ** 2)
            + 2 * (uerr + cost) * R
            + kap
            < j
        )
    else:
        assert (
            root(9 + ((3 - e0) * cf * R) ** 2 + (3 * F2 * R) ** 2) + (uerr + U2) * R < v
        )
        assert (
            root(9 + ((2 * e0 - 3) * cf * R) ** 2 + (3 * F2 * R) ** 2)
            + 2 * (uerr + U2) * R
            + kap
            < j
        )
    mean = up(cf + td * F + tmax * er * b * F * F / 2)
    assert Q(25 * lam, (lam - 1) * (lam + 4)) / b < Q("7.51")
    K = up(Q("7.51") * mean + tmax * er * (3 * F**2 + 2 * v**2 + j**2) / 2)
    assert K < (115 if l in (10, 12) else 100) and b * K * R < kap, (
        l,
        float(K),
        float(b * K * R),
    )
    # Slope ratio Hessian on the entire captured disk.
    ierr = up((1 + tmax) * td * F + (1 + td * R) * tmax * er * b * F * F / 2)
    sl = up(1 / low(3) + (mean + ierr) * R)
    assert sl * R < 1
    radius = Q({10: ".007", 12: ".0049", 14: ".0032"}.get(l, ".0054"))
    hess = up(2 * (2 * ierr + sl * sl / (1 - sl * R)) * (R / (R - radius)) ** 2)
    assert hess < 20
    gradient = 2 * (1 - b) / root(3) - hess * radius
    if l == 10:
        assert gradient > Q(".95") and (Q(".094") + 35 * radius) * hess < 8 * gradient
    else:
        assert gradient > 1 and 35 * (2 * radius) * 20 < 8
    assert delta * R < 1
    return K, S, hess, delta


def common():
    from math import factorial

    def exp_lower(x):
        return sum(Q(x) ** i / factorial(i) for i in range(36))

    b = Q(".0124")
    al = Q("1.342")
    be = Q(".685")
    assert al > (4 + 2 * b) / 3 and be > (2 + 4 * b) / 3
    assert 5 / ((b + 2) * (2 * b + 1)) > Q("2.4")
    assert 1 - 1 / (3 * Q("2.4")) > Q(".86")
    assert 1 / (1 - b) < Q("1.015")
    assert Q("2.5") / (1 - b) < Q("1.6") ** 2
    assert Q("1.6") ** 2 > Q("2.5") * Q("1.001")
    assert Q("3.75") * al < Q("5.04")
    assert (1 - b) * (
        Q(".67") * Q(".54") ** 2 - WIDTH - Q("1.73") * Q(".0141") * Q("2.38") * Q(".54")
    ) > Q(".15")
    assert Q("7.5") / (Q(".98") * Q(".985")) + 12 * Q(".032") * Q(".65") < Q("8.2")
    assert 1 / (1 - Q(".014")) < Q("1.015")
    assert 1 + 4 / b < exp_lower(6)
    assert 1200 < exp_lower("7.1")
    assert Q("4.5") ** 2 * Q("7.1") < Q("12.1") ** 2
    assert Q("4.5") * Q(4, 3) * (Q("2.67") + Q(1, 5)) / 400 < Q(".044")
    assert Q("1.3") ** 2 > Q(22, 7) ** 2 / 6 and Q(".62") ** 2 > Q(6, 16)
    assert (
        sum(Q(2 * j + 1, (j * (j + 1) - 2) ** 2) for j in range(2, 6)) + Q(3, 50)
        < Q(".75") ** 2
    )
    # Capture of genuine solutions, including the logarithmic singularity test.
    s = Q(".0058")
    q = Q(".94")
    assert s + root(10 * (Q(1, 12) + Q("1.6") * b * s / 4)) < q
    low_h = Q(".994")
    low_t = Q(".988")
    assert 1 - q * s > low_h and (1 - q * s) / (1 + q * s) > low_t
    A = root(Q("2.625") + q * q + 2 * s * q) / low_h
    W = A / low_t / low(low_t)
    assert W < Q("2") and Q("35") * A / 6 / low(low_t) < Q("11.4")
    assert 2 * root(Q(2, 3)) < Q("1.7") and 2 / low(3) < Q("1.2")
    assert (16 + 6 * s) / (low_h * low_t) < 17
    for x, y in (
        (Q("1.59"), Q("1.6")),
        (4, Q("4.1")),
        (Q("7.3"), Q("7.4")),
        (Q("8.8"), 9),
    ):
        assert x / low(low_t) < y
    u = b * s
    assert 2 / (u * u) < exp_lower(20)
    assert 12 * u * 21 / low_h < Q(".022") and 12 * u / low_h < Q(".001")
    assert (
        Q("1.59") * b + 2 * root(2) * (Q(2, 3) * Q("1.59") + al * 4) / low_h + Q(".022")
        < 19
    )
    assert Q("7.3") * b + 2 * root(2) * Q("14.6") * b / low_h + Q(".022") < Q(".65")
    assert 59 * s / (1 - Q(".005") * s) < Q(".35")
    assert Q(".35") < Q(".4") and 1 + Q(".35") + Q(".35") ** 2 / (
        2 * (1 - Q(".35"))
    ) < Q("1.5")
    assert Q("5.04") / (Q(".65") * low_t * low_h) < 12
    assert Q("11.4") * s < Q("7.6") * R
    tau = Q("1.9") * Q("11.4") / (1 - Q("11.4") * s * Q(".52") / Q(".95"))
    assert tau / (1 - (Q(8, 3) + s * tau) / 272) < 24
    f, v, j = Q("1.6"), Q("4.1"), Q("9")
    N = Q(".75") * (Q(2, 3) * f + al * v * 4)
    B = Q(".75") * (2 * f + al * v * 4 + be * j * Q("5.01"))
    assert B / low_h < 44 and N / low_h < 19
    assert 2 * 24 * Q("7.4") / (272 * low_h) + Q("1.2") * 17 < 25
    assert 24 * f / low_h < 39
    assert Q(".41") * (Q(".75") + root(33) / 270 + Q("1.3") / 4) < Q(".46")
    assert Q(".46") * 44 + Q("1.3") / 4 * 19 < 33
    assert Q(".46") * 25 / 4 + Q("1.3") * (Q(39, 16) + Q("3.4")) < 12
    assert (4 + 12 * s) / (1 - 33 * s) < Q("5.2")
    assert Q("5.2") * s < Q("1.9") * R
    for x, y in (
        ("1.6", "1.17"),
        ("2", "1.17"),
        ("7.4", "3"),
        ("17", "6.5"),
        ("4.1", "3.65"),
        ("9", "4"),
        ("1.7", "1.04"),
        ("1.2", ".75"),
    ):
        assert Q(x) * s < Q(y) * R
    assert Q("7.5") * b * s * s < Q(".031") * R
