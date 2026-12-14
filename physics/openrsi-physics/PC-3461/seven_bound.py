"""Order-7 global confinement from SEVEN_BOUND.md. Exact rational arithmetic."""

from collections import Counter
from fractions import Fraction as Q

from odd_extend_bounds import (
    WIDTH,
    projected_bounds,
    basis,
    c_upper,
    kernel,
    leg,
    low,
    moments,
    root,
    terms,
    up,
)
from verify_medium_phase import check_band
import seven_kernel

if not __debug__:
    raise RuntimeError("Enable assertions.")

ROW = (
    7,
    ".0437393",
    ".99881",
    ".34484",
    ".34366",
    ".321",
    ".3508",
    ".0533",
    ".58",
    "1.86",
    ".21",
    "1.22",
    "30",
    "6.04",
    ".747",
)
ell = 10
lam = ell * (ell + 1)
b = Q(10, 3 * lam - 8)
m = (1 - b) / 3
al, be = 2 * (1 - m), 2 * (1 - 2 * m)
E = Q(3 * lam - 8, 3)
h0 = Q(ROW[-1])
N = Q("4.84")
F2 = Q("2.62")
smax = Q(".60")
cb = (4 * b + 5) / ((2 + b) * (1 + 2 * b))
weight = Q("2.38")
f = root(weight)
hl = up(abs(moments.h(ell)) / low(2 * ell + 1))


def initial():
    assert ROW[0] == ell - 3 and WIDTH == Q(1, 10**9)
    check_band(ROW)
    assert m**3 * al**2 * be * (1 - b**2 * WIDTH) > Q(ROW[1])
    assert Q(ROW[7]) < Q("1.169") * m**3 * al
    assert b == Q(5, 161) and al < Q("1.355") and be < Q(".709")
    assert 1 / m < Q("3.1") and b * ell * ell > 3 and h0 > Q(2, 3)
    assert Q("2.375") < cb < weight
    assert 1 - 1 / (3 * cb) > Q(".859")
    assert (1 + b * WIDTH / (3 * cb)) / (1 - b * b * WIDTH / 3) < Q("1.001")
    assert weight * Q("1.001") < Q("1.6") ** 2
    assert weight / (1 - b) < Q("1.6") ** 2
    assert 4 * m / be < 2 and 2 * be < 6 - 4 * m / al
    assert weight * (2 + b) < N
    assert 3 * weight == Q("7.14")
    for sq, bound in [(15, 4), (75, Q("8.8")), (Q("52.5"), Q("7.3"))]:
        assert root(sq) + b * WIDTH / low(Q(".859") * WIDTH) < bound
    assert 1 / (1 - b) + WIDTH < Q("1.02") ** 2
    assert root(Q("12.5")) + 10 * b * Q("1.02") < Q("3.9")
    c, a, mid = Q("1.10"), Q("1.169"), Q("1.125")
    assert c * c > a and 1 < c < mid < a
    for x, y in [(c, mid), (mid, a)]:
        assert c * (x * x - a) ** 2 > 3 * a * a * (y - c) * (x - 1) ** 2
    assert 4 * c * c > 3 * a * a and c * weight < F2
    s = Q(".0004")
    q = green(s)[1]
    assert s * f * root((1 + q * s) / (1 - q * s)) < Q(".00067")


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
    assert energy < Q(".83") and lap < Q("3.36")
    return err, energy, lap


def green(s):
    hx = root(10 * (Q(1, 12) + Q("1.6") * b * s / 4))
    return hx, up((1 - b) * (s + hx))


def jensen(q, err, energy, lap):
    # Second integration by parts. No positive lower bound on Q/(b A) needed.
    derivative = f * (q * lap + 2 * root(F2 / 3) * energy)
    return 1 - up(b * weight + ((1 + err) * N + derivative) / lam)


def coarse(bounds):
    q = green(Q("1.02"))[1]
    dp = jensen(q, *bounds)
    assert q < 2 and dp > Q(".75")
    assert 2 * dp * smax > hl * f
    assert (1 - b) * (dp * smax**2 - WIDTH - hl * f * smax) > 1 - h0
    print("PASS twice-integrated length inequality, sigma < 0.60")


def jacobi():
    k = ki = 0
    for i in range(3, ell + 1):
        p, c = basis.diagonal(i)
        assert c * basis.integral(p) == 1
        k = max(k, root(c * c * basis.integral(basis.square(p))))
        ki = max(ki, up(c * basis.sup_bound(p, i)))
    assert k < Q("1.364")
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


def slab(s0, s, k, ki, bounds, *, shift=None):
    # FINITE_WIDE.md uses only the part with sigma² >= shift.
    offset = WIDTH if shift is None else shift
    price = Q(".000004") if shift is None else shift / s0
    meanprice = WIDTH / Q(".0004") ** 2 if shift is None else shift / s0**2
    # Green's formula with centered e/(1+e) in the weighted measure.
    var = cb - max(0, s0 * s0 - offset) ** 2 / (s * s * (1 + b * s * s))
    assert var > 0
    hx = up(
        2
        * (1 + b * s * s)
        * root(var * ((1 + b * s * s) / 12 + root(F2 / 180) * b * s))
    )
    q = up((1 - b) * (s + hx))
    lo = 1 - q * s
    h = max(h0, lo)
    assert lo > 0
    dp = jensen(q, *bounds)
    assert dp > 0
    dc = up((1 - b) * (hl * f + price))
    dlow = (1 - b) * dp * s0 - dc
    high = 1 + dc * s if dlow < 0 else 1 - dlow * s0
    if high < h:
        return "shift", None
    t0 = lo / high
    G = E * (1 - high) / high
    assert G > -2 * ell
    S = sum(up(1 / (G + i * (2 * ell + 1 - i))) for i in range(1, ell - 2))
    T = q
    for iteration in range(4):
        t = min(T, up((1 - h) / s0)) if s0 else T
        c = max(0, s0 * s0 - offset) / s
        aa = up(
            (1 - b) ** 2 * F2 + max(dc * dc + 2 * dc * s, t * t - 2 * (1 - b) * c * t)
        )
        A = up(root(aa) / h)
        M = up(Q(35, 6) * k * root(aa / (lo * h)))
        if iteration == 0 and G > 0:
            # For the full fourth moment use the upper bound on h in
            # BOTH the denominators and the bound for the potential.
            inv = [
                up(1 / (G + i * (2 * ell + 1 - i))) for i in reversed(range(ell - 2))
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
        assert M * s * S < 1
        T = min(t, up(M / E / (1 - M * s * S)))
        if dlow > T:
            return "gap", None
        if iteration < 3:
            h = max(h, 1 - T * s)
            assert h <= high
    hi = up((1 + hx * s) / h)
    W = up(A * root(hi) / t0)
    w = up(W * root(Q(2, 3)))
    d = max(T, dc)
    tx = up((q + d) / h)
    td = up(W * t0 / low(6))
    Zc = up(f * (tx + td * root(lam) / t0) / t0)
    d0 = dp - hl * Zc
    J = Q("7.8") + 6 * s
    Du = up((6 + J * W / low(3)) / (t0 * h))
    bm, _, r1, _, r0 = kernel(ell, k, ki)
    fg = up(w * root((r0 * r0 + r1 * r1 * Q("1.6") * b * s / t0) * N * b / (t0 * h)))
    # The signed primitive test replaces the second complementary inverse.
    B = up(
        25 * weight * b / t0
        + al * Q(".009") * td * J / (h * h * t0 * t0 * b)
        + r1 * N / (t0 * h)
        + r0 * lam * f * d / (low(t0) * h)
        + fg / b
    )
    cmean = up(bm * max(0, td * root(F2 / t0) - 1 + meanprice))
    C = up(high * Q("1.67") * W * W)
    loss = up(high * (M / k) ** 2 * gram(G) / (1 - M * s * S))
    assert d0 > 0
    test = (1 - bm / E) * d0 - (B + cmean + C + loss) / (E * (1 - b))
    test = 1 - up(1 - test)
    assert test > 0
    if test * s0 > c_upper(ell) * f / low(t0) + (1 + bm / E) * price:
        return "diagonal", None
    assert s <= Q(".05")
    assert t0 > Q(".94") and Q("8.8") / low(t0) < 10
    amplitude = up(10 * b * s * root(2 * ell + 4))
    assert amplitude < Q(".08")
    coeff = (
        2 - 1 / (1 - amplitude)
        if shift is None
        else 1 - amplitude / (3 * (1 - amplitude))
    )
    ul = up(Du * root(2 * ell + 1) / (lam - 3))
    entropy = up(3 * weight / (t0 * coeff) + 12 * f / low(t0) * s * ul)
    if shift is not None:
        sig, rad = projected_bounds(ell, test, (1 + bm / E) * shift, entropy)
        if sig < s0:
            return "entropy", None
        return "retain", (sig, rad, test, entropy)
    slack = up((1 + bm / E) * WIDTH / max(Q(".0004"), s0) ** 2)
    assert test > slack
    size = up(c_upper(ell) / (test - slack))
    sig = up(size * root(entropy / 15))
    rad = up(size * entropy / 12)
    if sig < s0:
        return "entropy", None
    return "retain", (sig, rad, test, entropy)


def main():
    initial()
    bounds = legendre()
    coarse(bounds)
    k, ki = jacobi()
    print("Jacobi norm bound", k)
    seven_kernel.verify()
    modes = Counter()
    kept = []
    assert smax == Q(60, 100)
    for i in range(60):
        mode, row = slab(Q(i, 100), Q(i + 1, 100), k, ki, bounds)
        modes[mode] += 1
        if row is not None:
            kept.append(row)
    print("Closed slabs", dict(modes))
    assert sum(modes.values()) == 60 and kept
    sigma = max(row[0] for row in kept)
    radius = max(row[1] for row in kept)
    assert Q(".0004") < sigma < Q(".0182")
    assert Q(".00067") < radius < Q(".0164")
    print("Upper bound on sigma", sigma)
    print("Upper bound on parameter radius", radius)
    print("PASS order 7 confinement at log(K/K_7) >= -b^2/10^9")


if __name__ == "__main__":
    main()
