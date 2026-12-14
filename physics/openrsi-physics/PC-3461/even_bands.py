"""Wider upper transition intervals at orders 8, 10 and 12 in EVEN_BANDS.md. Exact rational arithmetic."""

from collections import Counter
from fractions import Fraction as Q
from math import factorial
from odd_extend_jets import hessian

from odd_extend_bounds import (
    basis,
    kernel,
    leg,
    low,
    root,
    terms,
    up,
)
from verify_medium_phase import check_band

if not __debug__:
    raise RuntimeError("Enable assertions.")

ROW = (
    8,
    ".0437877",
    ".999178",
    ".3429",
    ".342",
    ".3237",
    ".347",
    ".05272",
    ".575",
    "1.848",
    ".18",
    "1.2",
    "30",
    "6.09",
    ".752",
)
WIDTH = Q(1, 10**5)


def confinement(ell):
    lam = ell * (ell + 1)
    b = Q(10, 3 * lam - 8)
    m = (1 - b) / 3
    al, be = 2 * (1 - m), 2 * (1 - 2 * m)
    E = Q(3 * lam - 8, 3)
    h0 = Q(ROW[-1])
    N = Q("5.07")
    F2 = Q("2.75")
    smax = Q(".60")
    f = root(Q("2.5"))
    hl = 0

    def initial():
        assert ell in (11, 13, 15)
        seed = m**3 * al**2 * be
        assert seed * (1 - b * b * WIDTH) > Q(ROW[1])
        assert Q(ROW[7]) < Q("1.142") * m**3 * al
        assert b < Q(".026")
        assert 1 / m < Q("3.1") and b * ell * ell > 3 and h0 >= Q(".75")
        cb = (4 * b + 5) / ((2 + b) * (1 + 2 * b))
        assert Q("2.3") < cb < Q("2.5")
        assert 1 - 1 / (3 * cb) > Q(".85")
        assert (1 + b * WIDTH / (3 * cb)) / (1 - b * b * WIDTH / 3) < Q("1.001")
        assert Q("2.5") * Q("1.001") < Q("1.61") ** 2
        assert Q("2.5") / (1 - b) < Q("1.61") ** 2
        assert 4 * m / be < 2 and 2 * be < 6 - 4 * m / al
        assert Q("3.75") * al < N
        for sq, bound in [(15, 4), (75, Q("8.8")), (Q("52.5"), Q("7.3"))]:
            assert root(sq) + b * WIDTH / low(Q(".85") * WIDTH) < bound
        assert 1 / (1 - b) + WIDTH < Q("1.014") ** 2
        assert root(Q("12.5")) + 10 * b * Q("1.014") < Q("3.9")
        c, a = Q("1.10"), Q("1.142")
        assert c * c > a and 1 < c < a
        assert c * (c * c - a) ** 2 > 3 * a * a * (a - c) * (c - 1) ** 2
        assert 4 * c * c > 3 * a * a
        assert c * Q("2.5") == F2

    def legendre():
        # Omit the resonant term. Bound the energy and the L² norm of D H_tilde.
        assert leg.N >= 2 * ell
        err = energy = lap = 0
        for i, mu, n, d in leg.COEFFS:
            if i == ell:
                err += leg.up(n, d)
                continue
            gap = abs(lam - mu)
            err += leg.up(n * mu, d * gap)
            energy += leg.up(mu * (n * lam) ** 2, (2 * i + 1) * (d * gap) ** 2)
            lap += leg.up((mu * n * lam) ** 2, (2 * i + 1) * (d * gap) ** 2)
        n = leg.N
        err = up(Q(err, leg.SCALE) + Q(2, n))
        assert err < 2 * (4 / Q(22, 7) - 1)
        energy = root(Q(energy, leg.SCALE) + Q(3 * ell**4, n**6))
        lap = root(Q(lap, leg.SCALE) + Q(9 * ell**4, n**4))

        return err, energy, lap

    def green(s):
        hx = root(10 * (Q(1, 12) + Q("1.61") * b * s / 4))
        return hx, up((1 - b) * (s + hx))

    def jensen(q, err, energy, lap):
        # Second integration by parts. No positive lower bound on Q/(b A) needed.
        derivative = f * (q * lap + 2 * root(F2 / 3) * energy)
        return 1 - up(b * Q("2.5") + ((1 + err) * N + derivative) / lam)

    def coarse(bounds):
        q = green(Q("1.014"))[1]
        dp = jensen(q, *bounds)
        assert q < 2 and dp > Q(".73")
        assert 2 * dp * smax > hl * f
        assert (1 - b) * (dp * smax**2 - WIDTH - hl * f * smax) > 1 - h0

    def jacobi():
        k = ki = 0
        for i in range(3, ell + 1):
            p, c = basis.diagonal(i)
            assert c * basis.integral(p) == 1
            k = max(k, root(c * c * basis.integral(basis.square(p))))
            ki = max(ki, up(c * basis.sup_bound(p, i)))
        assert k < Q("1.45")
        return k, ki

    def gram(G):
        # Frobenius bound for the weighted Gram matrix of e_n e_i, i < n.
        n = ell - 3
        gaps = [G + i * (2 * ell + 1 - i) for i in reversed(range(1, n + 1))]
        assert min(gaps) > 0
        inv = [up(1 / x) for x in gaps]
        return root(
            sum(
                c * inv[i] * inv[j] / 6
                for i, j, k, r, c in terms(ell)
                if j < n and k == r == n
            )
        )

    def slab(s0, s, k, ki, bounds):
        # Retain the lower shift and the last diagonal as in ELEVEN_BOUND.md.
        hx, q = green(s)
        lo = 1 - q * s
        h = max(h0, lo)
        assert lo > 0
        dp = jensen(q, *bounds)
        assert dp > 0
        dc = 0
        dlow = (1 - b) * (dp * s0 - WIDTH / s0)
        assert dlow > 0
        if dlow * s0 > 1 - h:
            return "shift", None
        high = 1 - dlow * s0
        t0 = lo / high
        G = E * dlow * s0 / high
        assert G > -2 * ell
        S = sum(up(1 / (G + i * (2 * ell + 1 - i))) for i in range(1, ell - 2))
        T = q
        for _ in range(4):
            t = min(T, up((1 - h) / s0)) if s0 else T
            c = max(0, s0 * s0 - WIDTH) / s
            aa = up(
                (1 - b) ** 2 * F2
                + max(dc * dc + 2 * dc * s, t * t - 2 * (1 - b) * c * t)
            )
            A = up(root(aa) / h)
            M = up(Q(35, 6) * k * root(aa / (lo * h)))
            if G > 0 and M * s * (S + 1 / G) >= 1:
                inv = [
                    up(1 / (G + i * (2 * ell + 1 - i)))
                    for i in reversed(range(ell - 2))
                ]
                z = (
                    (M * s / k) ** 4
                    * (h / high) ** 2
                    * sum(
                        c * inv[i] * inv[j] * inv[t] * inv[r]
                        for i, j, t, r, c in terms(ell)
                    )
                )
                if z < 1:
                    return "quartic", None
            assert M * s * S < 1, (ell, s, float(M * s * S))
            T = min(t, up(M / E / (1 - M * s * S)))
            if dlow > T:
                return "gap", None
            if _ < 3:
                h = max(h, 1 - T * s)
        assert h >= Q(".8")
        hi = up((1 + hx * s) / h)
        W = up(A * root(hi) / t0)
        w = up(W * root(Q(2, 3)))
        d = max(T, dc)
        tx = up((q + d) / h)
        d0 = dp
        J = Q("7.8") + 6 * s
        Du = up((6 + J * W / low(3)) / (t0 * h))
        bm, bs, r1, r2, r0 = kernel(ell, k, ki)
        fg = up(
            w * root((r0 * r0 + r1 * r1 * Q("1.61") * b * s / t0) * N * b / (t0 * h))
        )
        B = up(
            bs * Q("2.5") * b / t0
            + al * r2 * Du / (h * b)
            + r1 * N / (t0 * h)
            + r0 * lam * f * d / (low(t0) * h)
            + fg / b
        )
        cmean = up(bm * (1 + tx * Q("1.61") / t0))
        C = up(high * Q(35, 4) * w * w)
        loss = up(high * (M / k) ** 2 * gram(G) / (1 - M * s * S))
        assert d0 > 0
        test = (1 - bm / E) * d0 - (B + cmean + C + loss) / (E * (1 - b))
        test = 1 - up(1 - test)
        assert test * s0**2 > (1 + bm / E) * WIDTH, (ell, s0, float(test))
        return "diagonal", None

    initial()
    bounds = legendre()
    coarse(bounds)
    k, ki = jacobi()
    modes = Counter()
    edges = (
        [Q(".006")]
        + [Q(i, 100) for i in range(1, 61)]
        + [Q(i, 1000) for i in range(571, 580)]
    )
    edges.sort()
    for lo, hi in zip(edges, edges[1:]):
        mode, _ = slab(lo, hi, k, ki, bounds)
        modes[mode] += 1
    print("PASS order", ell - 3, "confinement", dict(modes))


def chart(l):
    R = Q(".025")
    kn = Q("1.45")
    lam = l * (l + 1)
    b = Q(10, 3 * lam - 8)
    F, U, Fmax, Umax, Z, v, j, g, gd, kap, V = map(
        Q,
        (
            "1.17",
            "2.78",
            "3",
            "2.85",
            "8.65",
            "4.05",
            "4.8",
            "1.08",
            ".78",
            ".088",
            "8.05",
        ),
    )
    S = sum(
        up((Q("1.9") if i <= 201 else Q("12.1")) / abs(lam - i * (i + 1)))
        for i in range(3, 401)
        if i != l
    ) + Q(".044")
    den = Q(".95") - V * R * S
    assert S < Q(".65") and den > 0
    tau = up(V * kn * (1 + V * R * S / den))
    delta = up(tau / (lam - Q(8, 3) - tau * R))
    h = up(1 / (1 - delta * R))
    er = up(1 / (1 - b * (3 * Fmax + 2 * Umax + kap) * root(l) * R / 3))
    ef = up(1 / (1 - b * Fmax * root(l) * R / 2))
    assert er > 1 and ef > 1 and h > 1
    al = (4 + 2 * b) / 3
    be = (2 + 4 * b) / 3
    a = up(h * ((1 - b) * ef * F + delta))
    assert tau * R < Q(l, 10)
    assert Q(2, 3) * (a + g * g * R) ** 2 < g * g and (a + g * g * R) ** 2 < 3 * gd * gd
    assert Q(35, 6) * a + Q(35, 4) * g * g * R < V
    assert Q(22, 7) * g * R < Q(".1")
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
    inv = Q(".674")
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
    moment = 0
    cf = up(
        moment / R
        + (delta / R + (1 + delta * R) * g * g * Q("1.28")) / (1 - b)
        + Q(".29") * F2
        + Q("1.28") * er * b * F * F / 2
    )
    e0 = b * lam / al
    assert 2 < e0 < 3
    uerr = up(b / al * (N2 * root(l) + h * g * F * l))
    assert 1 + (cf * cf + F2 * F2) * R**2 < F * F
    assert 1 + Q(1, l) + (Fa * R) ** 2 < F * F
    assert root(2 + Q(4, l)) + (cf / low(l) + Fs) * R < Fmax
    assert root(e0**2 + (e0 * cf * R) ** 2 + (U2 * R) ** 2) + uerr * R < U
    assert (root(3) * e0 + (e0 * cf + 2 * uerr) * R) / low(l) + Us * R < Umax
    assert root(3) * (e0 + uerr * R) + Uz * R < Z
    assert root(9 + ((3 - e0) * cf * R) ** 2 + (3 * F2 * R) ** 2) + (uerr + U2) * R < v
    assert (
        root(9 + ((2 * e0 - 3) * cf * R) ** 2 + (3 * F2 * R) ** 2)
        + 2 * (uerr + U2) * R
        + kap
        < j
    )
    mean = up(cf + td * F + tmax * er * b * F * F / 2)
    assert Q(25 * lam, (lam - 1) * (lam + 4)) / b < Q("7.51")
    K = up(Q("7.51") * mean + tmax * er * (3 * F**2 + 2 * v**2 + j**2) / 2)
    assert K < 125 and b * K * R < kap, (
        l,
        float(K),
        float(b * K * R),
    )
    # Slope ratio Hessian on the entire captured disk.
    ierr = up((1 + tmax) * td * F + (1 + td * R) * tmax * er * b * F * F / 2)
    sl = up(1 / low(3) + (mean + ierr) * R)
    assert sl * R < 1
    radius = Q(".002")
    hess = up(2 * (2 * ierr + sl * sl / (1 - sl * R)) * (R / (R - radius)) ** 2)
    assert hess < 12 and 2 * (1 - b) / root(3) - hess * radius > 1
    assert 35 * (2 * radius) * 20 < 8
    assert delta * R < 1
    return K, S, hess, delta


def capture(ell, delta):
    lam = ell * (ell + 1)
    b = Q(10, 3 * lam - 8)
    s = Q(".006")
    R = Q(".025")
    alpha, beta = (4 + 2 * b) / 3, (2 + 4 * b) / 3
    H, T, q = Q(".992"), Q(".988"), Q(".94")
    assert 10 * (Q(1, 12) + Q(".4025") * b * s) < (q - s) ** 2
    assert 1 - q * s > H and (1 - q * s) / (1 + q * s) > T
    a2 = (Q("2.75") + q**2 + 2 * q * s) / H**2
    assert a2 < Q("2.04") ** 2 * T**3
    assert (
        Q(2, 3) * Q("2.04") ** 2 < Q("1.7") ** 2 and Q("2.04") ** 2 < 3 * Q("1.2") ** 2
    )
    vmax = Q("11.6")
    assert Q(35, 6) ** 2 * a2 < vmax**2 * T and vmax * s < Q("8.05") * R
    assert Q("2.5") < Q("1.61") ** 2 * T
    # The variational test through index n-1 leaves no lower orders.
    assert (ell - 3) * Q("1.45") * vmax * s < Q("1.22")
    assert 2 * ell - (lam - Q(8, 3)) * q * s / (1 + q * s) > 20
    den = Q(".95") - vmax * s * Q(".65")
    tau = Q("1.45") * vmax * Q(".95") / den
    assert den > 0 and tau * s < Q(ell, 10)
    assert lam * tau < 20 * (lam - Q(8, 3) - tau * s)
    assert 20 * s < lam * delta * R
    u = b * s
    assert u < Q(".001") and 12 * u**2 < 10
    assert 2 / u**2 < sum(Q(20**i, factorial(i)) for i in range(42))
    assert 12 * u * 21 / H < Q(".072") and 12 * u / H < Q(".004")
    assert Q("1.415") ** 2 > 2
    L = Q(2, 3) * Q("1.59") + 4 * alpha
    assert L < Q("6.47")
    assert Q("1.59") * b + 2 * Q("1.415") * L / H + Q(".072") < 19
    assert Q("7.3") * b + 2 * Q("1.415") * Q("14.6") * b / H + Q(".072") < Q("1.5")
    assert 3 * 19 + 2 * Q("1.5") + Q("7.5") * b * u < 61
    M = Q(".91")
    assert 61 * s < M * (1 - Q(".020") * s)
    assert (19 + Q(".004") * M) * s < Q(".29")
    assert Q(1, 2) - M / 6 > Q(".34") and 1 / (2 * (1 - M / 3)) < Q(".72")
    E = Q("7.5") / Q(".34")
    assert E < 2 * T * Q("3.4") ** 2 and E < T * Q("4.8") ** 2
    assert (
        E < Q("4.7") ** 2 and (Q("4.7") + Q("7.5") * u) ** 2 < Q("1.2") * Q("4.3") ** 2
    )
    assert Q("4.3") ** 2 < T * Q("4.4") ** 2
    assert 2 * Q("4.3") + 6 * s < 10 * H * T
    assert Q("5.07") < 25**2 * b * H * T * Q(".71")
    assert Q("7.5") * u < Q(".01")
    F, v, j = Q("1.61"), Q("3.4"), Q("4.8")
    assert Q(".72") * (Q(2, 3) * F + 4 * alpha * v) < 15 * H
    assert Q(".72") * (2 * F + 4 * alpha * v + Q("5.01") * beta * j) < 30 * H
    assert 2 * 20 * Q("4.4") / (lam * H) + Q("1.2") * 10 < 14
    assert 20 * F / H + Q("1.7") * 25 < 76
    assert alpha < Q(".41") * b * H * (lam - 2)
    assert Q("1.3") ** 2 < Q(".40") ** 2 * ell
    assert Q(".41") * (Q(".75") + Q(6, lam - 2) + Q(".40")) < Q(".50")
    assert F**2 * (2 * ell + 5) < 10**2
    assert Q(".50") * 30 + Q(".40") * 15 < 23
    assert Q(".50") * 14 + Q(".40") * 76 < 38
    assert 10 + 38 * s < 15 * (1 - 23 * s)
    for bound, factor in [
        (F, "1.17"),
        (Q(25, ell), "1.17"),
        (Q("4.4"), "2.78"),
        (10, "8.65"),
        (v, "4.05"),
        (j, "4.8"),
        (Q("1.7"), "1.08"),
        (Q("1.2"), ".78"),
        (Q("7.5") * u, ".088"),
    ]:
        assert bound * s < Q(factor) * R
    assert (15 * s) ** 2 < ell * (Q("2.85") * R) ** 2


def main():
    from odd_extend_bounds import common

    common()
    assert Q(49, 108) < Q(".674") ** 2
    check_band(ROW)
    for ell in (11, 13, 15):
        confinement(ell)
        K, S, H, delta = chart(ell)
        capture(ell, delta)
        print("PASS chart and capture, order", ell - 3, "Delta", delta)
        assert Q("1.61") * Q(".006") < Q(".0097")
        d, lower, upper, drift = hessian(ell, Q(".0097"), Q(".025"), 125)
        assert d == 15 and lower > 8 and upper < 35 and drift < Q(".61")
        assert WIDTH < 4 * Q(".002") ** 2
        print("PASS degree 15 Hessian, slope curvature, order", ell - 3)


if __name__ == "__main__":
    main()
