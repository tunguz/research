"""Order-five attached disk. See FIVE_PATH.md. Requires python-flint."""

from fractions import Fraction as Q
from math import factorial
from angular_orders import FIVE_LOW, FIVE_HIGH
from odd_extend_bounds import root, low, up, basis, common
from odd_extend_jets import pencil, upper_sqrt
import verify_odd_peaks as shooting

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

ell, lam = 8, 72
b = Q(5, 104)
al, be = (4 + 2 * b) / 3, (2 + 4 * b) / 3
R, rho = Q(".020"), Q(".012")
delta = Q(".185")
assert b == Q(10, 3 * lam - 8) and lam == ell * (ell + 1)
F, U, Fmax, Umax, Z, v, j, g, gd, kap, V = map(
    Q,
    ("1.185", "2.86", "3.03", "3.15", "8.82", "4", "4.65", "1.14", ".8", ".19", "8.35"),
)


def chart():
    common()
    kn = Q("1.326")
    p, c = basis.diagonal(ell)
    assert c * basis.integral(p) == 1
    assert c**2 * basis.integral(basis.square(p)) < kn**2
    S = sum(
        up((Q("1.9") if i <= 201 else Q("12.1")) / abs(lam - i * (i + 1)))
        for i in range(3, 401)
        if i != ell
    ) + Q(".044")
    assert S < Q(".75")
    den = Q(".95") - V * R * S
    assert den > 0
    tau = up(V * kn * (1 + V * R * S / den))
    assert tau * R < Q(ell, 10) and tau / (lam - Q(8, 3) - tau * R) < delta
    assert Q(49, 108) < Q(".674") ** 2
    assert b * (3 * Fmax + 2 * Umax + kap) * root(ell) * R < 1
    h = up(1 / (1 - delta * R))
    er = up(1 / (1 - b * (3 * Fmax + 2 * Umax + kap) * root(ell) * R / 3))
    ef = up(1 / (1 - b * Fmax * root(ell) * R / 2))
    a = up(h * ((1 - b) * ef * F + delta))
    assert Q(2, 3) * (a + g * g * R) ** 2 < g * g and (a + g * g * R) ** 2 < 3 * gd * gd
    assert Q(35, 6) * a + Q(35, 4) * g * g * R < V and Q(22, 7) * g * R < Q(".1")
    tmax = up(1 / (1 - Q(22, 7) * g * R))
    td = up(g * tmax / low(2))
    N2 = up(er * (Q(2, 3) * F * Fmax + al * v * (Umax + 3 * Fmax)) / 2)
    B1 = up(
        h * (2 * delta * U + er * (2 * F * F + al * v * v + be * j * j) / 2) + gd * Z
    )
    B2 = up(
        h
        * (
            2 * delta * U / low(ell)
            + er
            * (
                2 * F * Fmax
                + al * v * (Umax + 3 * Fmax)
                + be * j * (3 * Fmax + 2 * Umax + kap)
            )
            / 2
        )
        + gd * Z / low(ell)
    )
    inv = Q(".674")
    U2 = inv * B1
    Us = inv * B2
    Uz = 2 * U2 + Q("3.5") * B1
    J = up(h * (N2 / low(ell) + lam * delta * F / ell) + g * F)
    r = up(h * al / (b * (lam - 2)))
    assert r < Q(".41")
    F2 = up(r * (U2 + B2 / (2 * low(ell))) + J / 2)
    Fs = up(
        r * (Us + root(2 * ell + 1) * B2 / (lam - 2) + Q("1.3") * B2 / low(ell))
        + Q("1.3") * J
    )
    Fa = up(r * Q("1.17") * B2 / low(ell) + Q(".55") * J)
    for i in (ell - 1, ell + 1):
        assert i * (i + 1) < Q(".55") ** 2 * (lam - i * (i + 1)) ** 2
    moment = 3 / (ell * ell * low(2 * ell + 1))
    cf = up(
        moment / R
        + (delta / R + (1 + delta * R) * g * g * Q("1.28")) / (1 - b)
        + Q(".29") * F2
        + Q("1.28") * er * b * F * F / 2
    )
    e0 = b * lam / al
    assert 2 < e0 < 3
    uerr = up(b / al * (N2 * root(ell) + h * g * F * ell))
    assert 1 + (cf * cf + F2 * F2) * R**2 < F * F
    assert 1 + Q(1, ell) + (Fa * R) ** 2 < F * F
    assert root(2 + Q(4, ell)) + (cf / low(ell) + Fs) * R < Fmax
    assert root(e0**2 + (e0 * cf * R) ** 2 + (U2 * R) ** 2) + uerr * R < U
    assert (root(3) * e0 + (e0 * cf + 2 * uerr) * R) / low(ell) + Us * R < Umax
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
    assert K < 180 and b * K * R < kap
    print("PASS order 5 complex chart, angular bound and spectral sum", K, S)


def capture():
    shooting.ctx.prec = 448
    x = shooting.peak(5)
    B = shooting.B
    warp, slope, a, amplitude = x
    p = a * slope + 2 * warp * (1 - warp)
    angular = 2 * warp * p * (-3 * a**3 * amplitude / 10 + 2 * (1 - warp) * (p - warp))
    assert B(FIVE_LOW.numerator) / FIVE_LOW.denominator < angular
    assert angular < B(FIVE_HIGH.numerator) / FIVE_HIGH.denominator
    beta = B(5) / 104
    sig2 = (2 * beta - x[2]) / (2 * (1 - beta) * beta)
    assert sig2 > 0 and sig2 < B(".0105") ** 2
    print("PASS order 5 peak mean from the axis slope", sig2.sqrt().str(10))
    s, H, T, q = map(Q, (".0105", ".989", ".979", ".94"))
    u = b * s
    N = Q("5.13")
    assert 2 < (5 + 4 * b) / ((2 + b) * (1 + 2 * b)) < Q("2.5")
    assert (2 + b) * Q("2.5") < N and Q("2.5") / (1 - b) < Q("1.63") ** 2
    assert Q("2.5") * (1 + b * s * s) < Q("1.6") ** 2
    assert s + root(10 * (Q(1, 12) + Q(".4") * u)) < q
    assert 1 - q * s > H and (1 - q * s) / (1 + q * s) > T
    # Endpoint estimates before the phase potential.
    assert 2 / u**2 < sum(Q(16**i, factorial(i)) for i in range(40))
    assert 12 * u * 17 / H < Q(".11") and 12 * u / H < Q(".007")
    f0 = Q("1.59")
    assert f0**2 > Q("2.5")
    assert f0 * b + 2 * root(2) * (Q(2, 3) * f0 + 4 * al) / H + Q(".11") < 19
    assert Q("7.3") * b + 2 * root(2) * Q("14.6") * b / H + Q(".11") < Q("2.5")
    assert 3 * 19 + 2 * Q("2.5") + Q("7.5") * u * b < 63
    M = Q(".68")
    assert 63 * s < M * (1 - Q(".035") * s)
    assert (19 + Q(".007") * M) * s < Q(".21")
    assert Q(1, 2) - M / 6 > Q(".38") and 1 / (2 * (1 - M / 3)) < Q(".65")
    assert Q("2.5") / (1 - Q(".21")) < Q("3.2")
    A = root(Q("3.2") + q * q + 2 * q * s) / H
    W = A / (T * low(T))
    assert W * root(Q(2, 3)) < Q("1.8") and W / low(3) < Q("1.3")
    V0 = Q("12.4")
    assert Q(35, 6) * A / low(T) < V0 and V0 * s < V * R
    tau = Q("1.326") * V0 * Q(".95") / (Q(".95") - V0 * s * Q(".75"))
    assert tau * s < Q(".8") and lam * tau < 20 * (lam - Q(8, 3) - tau * s)
    assert 20 * s < lam * delta * R
    f, y, z, w = map(Q, ("1.61", "3.2", "4.5", "4.2"))
    E = Q("7.5") / Q(".38")
    assert Q("2.5") < T * f**2 and E < 2 * T * y**2 and E < T * z**2
    assert (root(E) + Q("7.5") * u) ** 2 < Q("1.2") * T * w * w
    assert 2 * w + 6 * s < 9 * H * T and N < 13**2 * b * H * T * Q(".79")
    assert Q("7.5") * u < Q(".01")
    assert Q(".65") * (Q(2, 3) * f + 4 * al * y) < 13 * H
    assert Q(".65") * (2 * f + 4 * al * y + Q("5.01") * be * z) < 25 * H
    assert 40 * w / (72 * H) + Q("1.3") * 9 < 15
    assert 20 * f / H + Q("1.8") * 13 < 56
    assert Q("1.3") / low(8) < Q(".46")
    assert al < Q(".411") * b * H * 70
    assert Q(".411") * (Q(".674") + root(17) / 70 + Q(".46")) < Q(".491")
    assert 2 * w < 9 and f * root(21) < 9
    assert Q(".674") * 25 < 19 and Q(".674") * 15 < 34
    assert Q(".491") * 25 + Q(".46") * 13 < 19
    assert Q(".491") * 15 + Q(".46") * 56 < 34
    assert 9 + 34 * s < 12 * (1 - 19 * s)
    for row, limit in [
        (f, F),
        (Q(13, ell), F),
        (w, U),
        (9, Z),
        (y, v),
        (z, j),
        (Q("1.8"), g),
        (Q("1.3"), gd),
        (Q(".01"), kap),
    ]:
        assert row * s < limit * R
    assert 12 * s < min(Fmax, Umax) * low(ell) * R and f * s < R
    # Entropy on the resonant coordinate only.
    ul = (6 + Q("1.3") * (2 * w + 6 * s)) * root(17) / (H * T * 69)
    assert 2 / H < 3
    assert (Q("7.5") / (2 * T * Q(".38")) + 12 * f * s * ul) * s**2 < 15 * rho**2
    print("PASS real capture and resonant parameter bound", flush=True)


def curvature():
    degree = 31
    q = rho / R
    tail = (
        6
        * 180
        * q ** (degree - 1)
        * (
            (degree + 1) ** 2 / (1 - q)
            + 2 * (degree + 1) * q / (1 - q) ** 2
            + q * (1 + q) / (1 - q) ** 3
        )
    )
    assert tail < Q(".673")
    rows = pencil(ell, degree)
    x, y = upper_sqrt(3), upper_sqrt(17)
    assert rows[0][1] == rows[1][1] == 0
    assert 0 < rows[0][0] * y < Q(".158")
    error = tail
    for k, co in enumerate(rows[2:], start=3):
        mag = sum(abs(c) * x**i * y ** (k - i) for i, c in enumerate(co))
        error += k * (k - 1) * mag * rho ** (k - 2)
    assert error < Q(".733")
    assert -34 * rows[1][0] - error > 31 and -6 * rows[1][2] - error > 8
    assert Q(".158") ** 2 / 46 + Q(".00001") < 4 * rho**2
    print("PASS degree 31 Hessian, drift < .733, negative boundary at radius .012")

    return rows


if __name__ == "__main__":
    chart()
    capture()
    curvature()
