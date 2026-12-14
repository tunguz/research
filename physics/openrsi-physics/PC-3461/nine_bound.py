"""Order-9 global confinement in NINE_BOUND.md. Exact rational arithmetic."""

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

if not __debug__:
    raise RuntimeError("Enable assertions.")

# Format of BANDS in verify_medium_phase.py.
ROW = (
    9,
    ".0438187",
    ".999414",
    ".34141",
    ".3406",
    ".325",
    ".3431",
    ".05215",
    ".57",
    "1.845",
    ".12",
    "1.1",
    "30",
    "5.91",
    ".80",
)
ell = 12
lam = ell * (ell + 1)
b = Q(10, 3 * lam - 8)
m = (1 - b) / 3
al, be = 2 * (1 - m), 2 * (1 - 2 * m)
E = Q(3 * lam - 8, 3)
h0 = Q(ROW[-1])
N = Q("5.055")
F2 = Q("2.675")
smax = Q(".54")
f = root(Q("2.5"))
hl = up(abs(moments.h(ell)) / low(2 * ell + 1))


def initial():
    assert ROW[0] == ell - 3 and WIDTH == Q(1, 10**9)
    check_band(ROW)
    seed = m**3 * al**2 * be
    assert seed * (1 - b * b * WIDTH) > Q(ROW[1])
    assert Q(ROW[7]) < Q("1.116") * m**3 * al
    assert b == Q(1, 46) and al == Q(31, 23) and be == Q(16, 23)
    assert 1 / m < Q("3.1") and b * ell * ell > 3 and h0 >= Q(".80")
    cb = (4 * b + 5) / ((2 + b) * (1 + 2 * b))
    assert Q("2.4") < cb < Q("2.5")
    assert 1 - 1 / (3 * cb) > Q(".86")
    assert (1 + b * WIDTH / (3 * cb)) / (1 - b * b * WIDTH / 3) < Q("1.001")
    assert Q("2.5") * Q("1.001") < Q("1.6") ** 2
    assert Q("2.5") / (1 - b) < Q("1.6") ** 2
    assert 4 * m / be < 2 and 2 * be < 6 - 4 * m / al
    assert Q("3.75") * al < N
    for sq, bound in [(15, 4), (75, Q("8.8")), (Q("52.5"), Q("7.3"))]:
        assert root(sq) + b * WIDTH / low(Q(".86") * WIDTH) < bound
    assert 1 / (1 - b) + WIDTH < Q("1.012") ** 2
    assert root(Q("12.5")) + 10 * b * Q("1.012") < Q("3.8")
    c, a = Q("1.07"), Q("1.116")
    assert c * c > a and 1 < c < a
    assert c * (c * c - a) ** 2 > 3 * a * a * (a - c) * (c - 1) ** 2
    assert 4 * c * c > 3 * a * a
    assert c * Q("2.5") == F2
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
    assert energy < Q(".81") and lap < Q("3.59")
    return err, energy, lap


def green(s):
    hx = root(10 * (Q(1, 12) + Q("1.6") * b * s / 4))
    return hx, up((1 - b) * (s + hx))


def jensen(q, err, energy, lap):
    # Second integration by parts. No positive lower bound on Q/(b A) needed.
    derivative = f * (q * lap + 2 * root(F2 / 3) * energy)
    return 1 - up(b * Q("2.5") + ((1 + err) * N + derivative) / lam)


def coarse(bounds):
    q = green(Q("1.012"))[1]
    dp = jensen(q, *bounds)
    assert q < 2 and dp > Q(".80")
    assert 2 * dp * smax > hl * f
    assert (1 - b) * (dp * smax**2 - WIDTH - hl * f * smax) > 1 - h0
    print("PASS twice-integrated length inequality, sigma < 0.54")


def jacobi():
    k = ki = 0
    for i in range(3, ell + 1):
        p, c = basis.diagonal(i)
        assert c * basis.integral(p) == 1
        k = max(k, root(c * c * basis.integral(basis.square(p))))
        ki = max(ki, up(c * basis.sup_bound(p, i)))
    assert k < Q("1.397")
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
    # Retain the lower shift and the last diagonal as in ELEVEN_BOUND.md.
    hx, q = green(s)
    lo = 1 - q * s
    h = max(h0, lo)
    assert lo > 0
    dp = jensen(q, *bounds)
    assert dp > 0
    dc = up((1 - b) * (hl * f + price))
    dlow = (1 - b) * dp * s0 - dc
    if dlow * s0 > 1 - h:
        return "shift", None
    high = 1 + dc * s
    t0 = lo / high
    G = E * (dlow * s0 if dlow >= 0 else -dc * s)
    assert G > -2 * ell
    S = sum(up(1 / (G + i * (2 * ell + 1 - i))) for i in range(1, ell - 2))
    T = q
    for _ in range(4):
        t = min(T, up((1 - h) / s0)) if s0 else T
        c = max(0, s0 * s0 - offset) / s
        aa = up(
            (1 - b) ** 2 * F2 + max(dc * dc + 2 * dc * s, t * t - 2 * (1 - b) * c * t)
        )
        A = up(root(aa) / h)
        M = up(Q(35, 6) * k * root(aa / (lo * h)))
        if _ == 0 and G > 0 and M * s * (S + 1 / G) >= 1:
            inv = [
                up(1 / (G + i * (2 * ell + 1 - i))) for i in reversed(range(ell - 2))
            ]
            z = (M * s / k) ** 4 * sum(
                c * inv[i] * inv[j] * inv[t] * inv[r] for i, j, t, r, c in terms(ell)
            )
            if z < 1:
                return "quartic", None
        assert M * s * S < 1, (ell, s, float(M * s * S))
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
    # Poincare controls x(X)-X with the exact square-root endpoint weight.
    td = up(W * t0 / low(6))
    Zc = up(f * (tx + td * root(lam) / t0) / t0)
    d0 = dp - hl * Zc
    J = Q("7.6") + 6 * s
    Du = up((6 + J * W / low(3)) / (t0 * h))
    bm, bs, r1, r2, r0 = kernel(ell, k, ki)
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
    loss = up(high * (M / k) ** 2 * gram(G) / (1 - M * s * S))
    assert d0 > 0
    test = (1 - bm / E) * d0 - (B + cmean + C + loss) / (E * (1 - b))
    test = 1 - up(1 - test)
    assert test > 0, (ell, s, float(test))
    if test * s0 > c_upper(ell) * f / low(t0) + (1 + bm / E) * price:
        return "diagonal", None
    assert s <= Q(".04")
    # Update the entropy constant at each surviving slab.
    assert t0 > Q(".96") and Q("8.8") / low(t0) < 9
    amplitude = up(9 * b * s * root(2 * ell + 4))
    assert amplitude < Q(".042")
    coeff = (
        2 - 1 / (1 - amplitude)
        if shift is None
        else 1 - amplitude / (3 * (1 - amplitude))
    )
    ul = up(Du * root(2 * ell + 1) / (lam - 3))
    entropy = up(Q("7.5") / (t0 * coeff) + 12 * f / low(t0) * s * ul)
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
    modes = Counter()
    kept = []
    assert smax == Q(54, 100)
    for i in range(54):
        mode, row = slab(Q(i, 100), Q(i + 1, 100), k, ki, bounds)
        modes[mode] += 1
        if row is not None:
            kept.append(row)
    print("Closed slabs", dict(modes))
    assert sum(modes.values()) == 54 and kept
    sigma = max(row[0] for row in kept)
    radius = max(row[1] for row in kept)
    assert Q(".0004") < sigma < Q(".014")
    assert Q(".00067") < radius < Q(".0128")
    print("Upper bound on sigma", sigma)
    print("Upper bound on parameter radius", radius)
    print("PASS order 9 confinement at log(K/K_9) >= -b^2/10^9")


if __name__ == "__main__":
    main()
