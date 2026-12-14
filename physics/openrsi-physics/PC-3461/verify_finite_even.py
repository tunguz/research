"""Finite spectral test, see FINITE_EVEN.md."""

from fractions import Fraction as F
from math import isqrt
import verify_basis_norms as basis
import verify_legendre_sums as leg
from verify_quartic import terms


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def up(x):
    return F(1 + (x.numerator * 10**10) // x.denominator, 10**10)


def root(x):
    return F(1 + isqrt(x.numerator * 10**20 // x.denominator), 10**10)


def score(l, H, s0, s, k, data, I):
    # Input bounds on the mean shift and on Q/(b A).
    b = F(10, 3 * l * (l + 1) - 8)
    m = (1 - b) / 3
    alpha = 2 * (1 - m)
    err, der, en, rho, rho2, X = data
    z = F(5, 2)
    f = root(z)
    e1 = root(z / (1 - b))
    hx = root(4 * z * (F(1, 12) + e1 * b * s / 4))
    q = up((1 - b) * (s + hx))
    lo = 1 - q * s
    assert lo > 0
    energy = alpha * z * 3 / 2
    N = z * 3 * alpha / 2
    # Shift via the nonresonant Legendre inverse.
    loss = up(
        (z + (N * (1 + err) + q * root(X * energy / b / lo)) / (b * l * (l + 1))) * b
    )
    d = (1 - b) * (1 - loss)
    assert d > 0
    if d * s0 * s0 > 1 - H:
        return (0, "shift")
    h = max(lo, H)
    e2 = z * F("1.05")
    u = 1 + hx * s

    # t <= (1+hx*s)/h, t>=lo
    def estimates(h):
        dd = up((1 - h) / s0) if s0 else q
        aa = up((1 - b) ** 2 * e2 + min(q * q, dd * dd))
        if s0 > 0:
            aa = min(
                aa,
                up(
                    (1 - b) ** 2 * e2
                    + max(0, (1 - h) * ((1 - h) / (s0 * s0) - 2 * (1 - b)))
                ),
            )
        A = up(root(aa) / h)
        M = up(F(35, 6) * k * root(aa / (lo * h)))
        return A, M

    # Spectral gap, with a fourth-moment test in low dimensions.
    G = l * l * d * s0 * s0
    S = sum(up(1 / (G + j * (2 * l + 1 - j))) for j in range(1, l - 2))
    A, M = estimates(h)
    if l <= 27 and s0 > 0 and M * s * (S + 1 / G) >= 1:
        inv = [up(1 / (G + j * (2 * l + 1 - j))) for j in reversed(range(l - 2))]
        fourth = sum(
            c * inv[i] * inv[j] * inv[t] * inv[m] for i, j, t, m, c in terms(l)
        )
        qt = (M * s / k) ** 4 * fourth
        if qt < 1:
            return (up(qt), "quartic")
    for _ in range(4):
        assert M * s * S < 1, (l, s, M * s * S)
        T = up(M / (l * l * (1 - M * s * S)))
        if d * s0 > T:
            return (0, "coarse")
        h = max(h, 1 - T * s)
        A, M = estimates(h)
    assert M * s * S < 1
    # Shift in the x -> X coordinates
    hi = u / h
    W = up(A * root(hi) / lo)
    w = up(W * root(F(2, 3)))
    # Last diagonal, including the two complementary inverses.
    P = F(35, 6) * k
    mean = F(35, 6)
    sup = F(35, 2) * I + mean
    r1 = up(P * root(rho / l))
    r2 = up(P * root(rho2) / l**2)
    r0 = P / (2 * l)
    J = up(2 * (3 * f + root(3 * z) + 3 * z * b * s / 2) + 6 * s)
    D = up(6 / (lo * h) + J * W / (root_lower(F(3)) * lo * h))
    rhosq = r0**2 + r1**2 * f * b * s / lo
    fg = up(w * root(rhosq * energy * b / (lo * h)))
    B = up(
        sup * z * b / (lo * h)
        + (alpha * r2 * b * D + r1 * N * b * b / lo + h * b * fg) / (h * b) ** 2
    )
    cmean = up(mean * (1 + (q + T) * e1 / (lo * h)) / h)
    C = up(F(35, 4) * w * w)
    low = up(M * M * S / (1 - M * s * S))
    corr = up(mean / h + r0 * l * (l + 1) * s * f / root_lower(lo) / h**2)
    test = up((B + cmean + C + low) / (d * l * l) + corr / (l * l))
    assert test < 1, (l, s, test)
    return test, "diagonal"


def root_lower(x):
    return root(x) - F(1, 10**10)


def main():
    from collections import Counter

    counts = Counter()
    worst = {}
    table = basis.bounds()
    b = F(".0141")
    s = F(".54")
    assert (1 - b) * (F(".67") * s * s - F("1.73") * b * F("2.38") * s) > F(".15")
    assert F(10, 3 * 15 * 16 - 8) < b
    m = (1 - b) / 3
    assert F(".05127") < F("1.08") * 2 * m**3 * (1 - m)
    z = F("1.05")
    assert z * F(".45") ** 2 > 3 * F("1.08") ** 2 * F(".03")
    assert 4 * z * z > 3 * F("1.08") ** 2
    for l in range(15, 202, 2):
        H = F(".85") if l < 21 else F(".904")
        k, I = table[l]
        data = leg.with_weight(l)
        assert 2 / H <= F(5, 2)
        for i in range(54):
            value, method = score(l, H, F(i, 100), F(i + 1, 100), k, data, I)
            counts[method] += 1
            assert value < 1
            worst[method] = max(worst.get(method, (F(-1), 0, 0)), (value, l - 3, i))
    print("PASS all 94 even orders from 12 to 198", dict(counts))
    for method in ["quartic", "diagonal"]:
        value, n, i = worst[method]
        print(method, "upper bound", up(value), "at n =", n, "slab", i)


if __name__ == "__main__":
    main()
