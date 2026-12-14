"""Global confinement for order 11 in ELEVEN_BOUND.md, using only rationals."""

from collections import Counter
from fractions import Fraction as Q
from math import factorial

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

if not __debug__:
    raise RuntimeError("Enable assertions.")

ell = 14
lam = ell * (ell + 1)
b = Q(10, 3 * lam - 8)
m = (1 - b) / 3
al, be = 2 * (1 - m), 2 * (1 - 2 * m)
E = Q(3 * lam - 8, 3)
h0 = Q(".821")
N = Q("5.041")
F2 = Q("2.65")
smax = Q(".60")


def initial():
    # Phase bounds use the order-10 row of verify_medium_phase.py.
    assert WIDTH == Q(1, 10**9) and h0 > Q(".8")
    seed = m**3 * al**2 * be
    assert seed * (1 - b * b * WIDTH) > Q(".043837")
    assert Q(".0519") < Q("1.095") * m**3 * al
    assert b < Q(".01608") and al < Q("1.3441") and be < Q(".6882")
    assert 1 / m < Q("3.1") and b * ell * ell > 3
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
    # The pointwise mean-square inequality with the larger R ceiling.
    f, a = Q("1.06"), Q("1.095")
    assert f * f > a and 1 < f < a
    assert f * (f * f - a) ** 2 > 3 * a * a * (a - f) * (f - 1) ** 2
    assert 4 * f * f > 3 * a * a
    assert f * Q("2.5") == F2
    # Smoothed length estimate with shifted mean.
    A, H, n = Q("1.017"), Q("2.5"), Q("2.017")
    h, r = Q("1.28"), Q(".3")
    assert 1 / (1 - b) < A and 2 + b < n
    assert (4 / Q("3.14159")) ** 2 * (1 + b / 4) < h * h
    assert (1 + r * h * n) * H < Q("4.44")
    assert (r * h * 4 * (2 + b / 4) * H) ** 2 * A < Q("7.8") ** 2
    assert (h / 4 + r * 2 * h) ** 2 * H < Q("1.73") ** 2
    S = Q("2.36")
    assert 1 + 4 / b < sum(S ** (2 * i) / factorial(i) for i in range(26))
    assert 1 - b * (Q("4.44") + Q("7.8") * S) > Q(".63")
    assert 2 * Q(".63") * smax > Q("1.73") * b * S
    assert (1 - b) * (Q(".63") * smax**2 - WIDTH - Q("1.73") * b * S * smax) > 1 - h0
    # Direct elementary estimate when sigma < .0004.
    s = Q(".0004")
    q = up((1 - b) * (s + root(10 * (Q(1, 12) + Q("1.6") * b * s / 4))))
    assert s * root(Q("2.5") * (1 + q * s) / (1 - q * s)) < Q(".00067")


def weighted_legendre():
    # Same omitted Legendre coefficient, enlarged weight for sigma <= .60.
    assert leg.N >= 2 * ell
    err = der = energy = 0
    for i, mu, n, d in leg.COEFFS:
        if i == ell:
            err += leg.up(n, d)
            continue
        gap = abs(lam - mu)
        err += leg.up(n * mu, d * gap)
        der += leg.up(n * lam * (2 * i + 1), 2 * d * gap)
        energy += leg.up(mu * (n * lam) ** 2, (2 * i + 1) * (d * gap) ** 2)
    n = leg.N
    err = up(Q(err, leg.SCALE) + Q(2, n))
    assert err < 2 * (4 / Q(22, 7) - 1)
    der = up(Q(der, leg.SCALE) + Q(2 * ell * ell, n**2))
    energy = up(Q(energy, leg.SCALE) + Q(3 * ell**4, n**6))
    c = up(der * b * root(Q("2.5")) * smax)
    wt = up(((c + root(c * c + 4 * energy)) / 2) ** 2)
    assert wt > energy and (wt - energy) ** 2 > c * c * wt
    return err, wt


def slab(s0, s, k, ki, err, wt, *, shift=None):
    # FINITE_WIDE.md uses only the part with sigma² >= shift.
    offset = WIDTH if shift is None else shift
    price = Q(".000004") if shift is None else shift / s0
    # Same spectral comparison as odd_extend_bounds.spectral.
    f = root(Q("2.5"))
    hx = root(10 * (Q(1, 12) + Q("1.6") * b * s / 4))
    q = up((1 - b) * (s + hx))
    lo = 1 - q * s
    h = max(h0, lo)
    assert lo > 0
    hl = up(abs(moments.h(ell)) / low(2 * ell + 1))
    dp = 1 - up(b * Q("2.5") + ((1 + err) * N + q * root(wt * N / (lo * b))) / lam)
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
    Zc = up(
        tx * root(Q("3.1") * N / (lo * b * t0**3))
        + Q("2.5") * (1 + 1 / t0) * b * root(2 * ell + 1)
    )
    d0 = dp - hl * Zc
    J = 16 + 6 * s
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
    loss = up(high * M * M * S / (1 - M * s * S))
    assert d0 > 0
    test = (1 - bm / E) * d0 - (B + cmean + C + loss) / (E * (1 - b))
    test = 1 - up(1 - test)
    assert test > 0, (ell, s, float(test))
    if test * s0 > c_upper(ell) * f / low(t0) + (1 + bm / E) * price:
        return "diagonal", None
    assert s <= Q(".03")
    # Update the entropy constant at each surviving slab.
    assert t0 > Q(".97") and Q("8.8") / low(t0) < 9
    amplitude = up(9 * b * s * root(2 * ell + 4))
    assert amplitude < Q(".025")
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
    err, wt = weighted_legendre()
    k, ki = basis.bounds()[ell]
    assert k < Q("1.426")
    print("PASS initial inequalities and weighted Legendre bounds")
    print("Jacobi norm bound", k)
    edges = [Q(i, 1000) for i in range(31)] + [Q(i, 100) for i in range(4, 61)]
    assert edges[0] == 0 and edges[-1] == smax
    modes = Counter()
    kept = []
    for y, z in zip(edges, edges[1:]):
        assert y < z
        mode, row = slab(y, z, k, ki, err, wt)
        modes[mode] += 1
        if row is not None:
            kept.append(row)
    print("Closed slabs", dict(modes))
    assert sum(modes.values()) == 87 and kept
    sigma = max(row[0] for row in kept)
    radius = max(row[1] for row in kept)
    assert Q(".0004") < sigma < Q(".0099")
    assert Q(".00067") < radius < Q(".0089")
    print("Upper bound on sigma", sigma)
    print("Upper bound on parameter radius", radius)
    print("PASS order 11 confinement at log(K/K_11) >= -b^2/10^9")


if __name__ == "__main__":
    main()
