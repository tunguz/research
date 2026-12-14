"""Check all explicit odd caps in EFFECTIVE_TAIL.md."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from verify_medium_phase import BANDS
from verify_basis_norms import diagonal, integral, square, sqrt_up
from verify_quartic import terms

if not __debug__:
    raise RuntimeError("Run without -O to check all inequalities.")


def exp_lower(x):
    return sum(x**i / factorial(i) for i in range(32))


def hom_b(b):
    m = (1 - b) / 3
    return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


def up(x):
    return F(1 + x.numerator * 10**10 // x.denominator, 10**10)


pi0 = F("3.14159")


def check_smoothed():
    b = F(".019")
    A, H, n = F("1.02"), F(5, 2), F("2.019")
    h, r = F("1.28"), F(".3")
    assert 1 / (1 - b) < A and 2 + b <= n
    assert (4 / pi0) ** 2 * (1 + b / 4) < h**2
    assert (1 + r * h * n) * H < F("4.44")
    assert (r * h * 4 * (2 + b / 4) * H) ** 2 * A < F("7.8") ** 2
    assert (h / 4 + r * 2 * h) ** 2 * H < F("1.73") ** 2
    assert F("1.02") * F(5, 2) < F("1.6") ** 2


@lru_cache(None)
def kernel(l):
    p, c = diagonal(l)
    assert c * integral(p) == 1
    return sqrt_up(c * c * integral(square(p)))


def check_slab(l, b, H, v, t, r, s):
    # r <= sigma <= s. Minimum of the quadratic lower bound for delta.
    d0 = (1 - b) * (-v * v / (4 * t) if 2 * t * r <= v else r * (t * r - v))
    if d0 > 1 - H:
        return None
    q = (1 - b) * s * (s + sqrt_up(10 * (F(1, 12) + F("1.6") * b * s / 4)))
    assert q < 1
    d = min(q, max(abs(1 - H), abs(d0)))
    a2 = up(((F("7.5") * (1 - b) + 2 * max(0, -d0)) * s * s + d * d) / ((1 - q) * H))
    E = 10 / (3 * b * (1 - d0))
    gaps = [E - (j + 3) * (j + 4) + F(8, 3) for j in range(l - 2)]
    assert min(gaps) > 0
    inv = [up(1 / g) for g in gaps]
    w = F(35, 6) ** 2 * a2
    test = w * sum(up(kernel(j + 3) * c) for j, c in enumerate(inv)) ** 2
    if test < 1:
        return ("diagonal", up(test))
    assert l <= 26, (l, s, test)
    fourth = sum(c * inv[i] * inv[j] * inv[k] * inv[m] for i, j, k, m, c in terms(l))
    val = w * w * fourth
    assert val < 1, (l, s, float(val))
    return ("quartic", up(val))


def check_finite(n):
    l = n + 3
    b0 = F(10, 3 * l * (l + 1) - 8)
    b = b0 * (1 - F(2800, l**4))
    assert b < F(".019") and b0 > b > F(10, 3 * (l + 1) * (l + 2) - 8)
    if n >= 55:
        k, A, C = F(".043895589"), F(".54915"), F("5.642")
    else:
        band = max(row for row in BANDS if row[0] <= max(10, n))
        k, A, C = map(F, (band[1], band[8], band[13]))
    assert hom_b(b) > k
    H = 1 / (b * (A * (n + 1) + C / pi0) ** 2)
    S = next(F(i, 10) for i in range(23, 40) if 1 + 4 / b < exp_lower(F(i, 10) ** 2))
    v = F("1.73") * b * S
    t = 1 - F("4.44") * b - F("7.8") * b * S
    assert t > 0
    scores = []
    r = F(0)
    while r < F("1.01"):
        s = up(max(r * F("1.08"), F(1, l * l)))
        test = check_slab(l, b, H, v, t, r, s)
        if test is None:
            break
        scores.append((test[0], test[1], n, s))
        r = s
    return scores


def check_large():
    # All numerical bounds here use l>=200. The displayed terms
    # log(3l)^alpha/l^beta decrease for the exponents used.
    N, L, rootL = F(200), F("6.4"), F("2.53")
    assert exp_lower(L) > 3 * N and rootL**2 > L
    assert 12000 * L < N**3
    assert F(10, 3) * (1 - 1 / N) / (1 + 1 / N) > 3
    b = F(10, 3) / N**2
    assert hom_b(b) > F(".043895589")
    H = F(".982")
    assert H * F(10, 3) * (F(".54915") * (1 - 2 / N) + F("5.642") / (pi0 * N)) ** 2 < 1
    assert 1 + 4 / b < exp_lower(F(12))
    assert b**2 * 12 < F(".0003") ** 2
    s = F(".155")
    assert (1 - b) * (F(".76") * s**2 - F("1.73") * F(".0003") * s) > 1 - H
    assert 1 - H > b**2 * 12
    assert 10 * (F(1, 12) + F("1.6") * b * s / 4) < F(".92") ** 2
    assert F(".92") + s < F("1.08")
    assert 1 - F("1.08") * s > F(".83")
    assert F("7.5") + F("1.08") ** 2 + 2 * (1 - H) < F("3.3") ** 2 * F(".83") * H
    assert F("4.5") * F(35, 6) * F("3.3") < 87
    assert F(".76") * (1 - b) > F(".75")
    assert F("1.73") ** 2 * F(10, 3) ** 2 * 2 < 1000 * 4 * F(".03")
    assert (87 / F(".49")) ** 2 < 4 * F(".72") * 11000
    assert 2 * (1 + 2 / (F(".72") * s**2)) < exp_lower(F("5.5"))
    assert 87 * s * rootL * F("5.5") / (2 * N) < F(".47")
    print("PASS uniform odd bound for n >= 199")


def main():
    check_large()
    check_smoothed()
    scores = []
    for n in range(9, 199, 2):
        scores.extend(check_finite(n))
    for method in ["diagonal", "quartic"]:
        subset = [w for w in scores if w[0] == method]
        assert max(subset)[1] < 1
        print(
            "PASS",
            method,
            len(subset),
            "worst bound",
            max(subset)[1],
            "at n",
            max(subset)[2],
        )


if __name__ == "__main__":
    main()
