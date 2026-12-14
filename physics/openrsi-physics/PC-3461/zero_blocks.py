"""Exact coefficient boxes for the order-zero disk and attachment in ZERO_BLOCKS.md."""

from functools import lru_cache
from fractions import Fraction as F
from math import factorial, isqrt

from zero_attachment import A, b, frac, mean, p, tensor, scale

if not __debug__:
    raise RuntimeError("Use assertions.")

# Every nonnegative bound below is an integer in units of 1/S.
S = 10**9
N = 2 * S // 5
J, K = 8, 8
XS = (2, 4, 5, 6, 7, J)
VS = (4, 5, 6, 7, K)


def ceildiv(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def top(x):
    x = F(x) * S
    return ceildiv(x.numerator, x.denominator)


def root(x):
    """Integer upper square root. Perfect squares are unchanged."""
    assert x >= 0
    return isqrt(x - 1) + 1 if x else 0


def sqrtup(x):
    return root(ceildiv(x.numerator * S * S, x.denominator))


def mult(a, b):
    return ceildiv(a * b, S)


def ratio(a, b):
    return ceildiv(a * S, b)


def norm(v):
    return root(sum(x * x for x in v))


def k2(i):
    return factorial(i + 3) // factorial(i - 3)


def check_constants():
    # Bessel bounds on the output tails of F, valid for all modes.
    for i, bound in ((5, "1.06"), (8, ".67")):
        c = i * (i + 1) - 6
        g = c - 6
        ker = F(".372") ** 2 * (F(c, g) ** 2) + F(".743") ** 2 * 4 * c / g**2
        rem = sum(
            F((2 * l + 1) * 225, 98 * (l * (l + 1) - 12) ** 2) for l in range(i, 151)
        ) + F(5, 150**2)
        # 6b=15/7. Use the coefficient (6b)^2 / 2.
        assert sqrtup(ker) + sqrtup(rem) < top(bound)
    assert F(156, 112) == F(39, 28) < F("1.4")
    assert F(24 * 9 + 30, 14 * 18) < F(".98")
    assert frac(p(4, 3)[1]) ** 2 * scale(4, 3) == F(315, 16)
    assert F(315, 16) * F(1, 4) * F(3, 4) ** 3 < F("1.45") ** 2
    row = F(".372") ** 2 * F(14, 8) ** 2 + F(".743") ** 2 * 4 * 14 / 64
    assert sqrtup(row) + top(F(15, 56) * F("1.45")) < top("1.35")
    total = 0
    for j in range(1, 9):
        f, _, _, s = tensor(4, j, 4)
        _, _, d, t = tensor(3, j, 3)
        assert s == F(2 * j + 1, 560**2) and t == F(2 * j + 1) * F(7, 720) ** 2
        if j in (1, 3):
            assert not f and not d
        total += (2 * j + 1) * (frac(f) / 560 - F(39, 28) * frac(d) * F(7, 720)) ** 2
    assert total < F(".75") ** 2
    assert F(66 * 9 + 30, 14 * 60) < F(".75")
    # Mean estimate via the weighted fourth power.
    assert F(35, 16) ** 2 * frac(mean(A**2)) < F("1.598") ** 2
    assert F(".8") + F(3, 8) * 6 * F("1.598") * F(9, 14) < F("3.112")
    assert 3 * F(".372") ** 2 > F(9, 14) ** 2 and 3 * F(".743") ** 2 > 4 * F(9, 14) ** 2
    assert F(720, k2(7)) * F(7 * 10, 2) < F(".409") ** 2
    print("PASS weighted mean, mode norm, tail and evaluation constants")


def entries(i, j, k):
    f, t, h, s = tensor(i, j, k)
    r = frac(mean(A**3 * p(3, 3) * p(j, 0) * p(k, 3))) if i == 3 else F(0)
    t2 = F(720, k2(i)) if i >= 4 else F(1)
    return (
        frac(f) ** 2 * s,
        frac(t) ** 2 * s * t2,
        frac(h) ** 2 * s,
        (r - frac(h)) ** 2 * frac(b) ** 2 * s,
    )


def operators():
    # Fields 0,1,2,3 are F, T, D, b(R_3-D) respectively.
    rows = ({i: [] for i in VS}, {i: [] for i in XS}, {3: []}, {3: []})
    for j in range(1, J + 1):
        for k in range(3, K + 1):
            if j == J and k == K:
                for r, c in zip(rows, ("2.05", "1.74", "1.24", ".6")):
                    for out in r.values():
                        out.append((j, k, top(c)))
                continue
            masses = [dict.fromkeys(r, F(0)) for r in rows]
            for i in range(2, 17):
                js = range(j, i + k + 1) if j == J else (j,)
                ks = range(k, i + j + 1) if k == K else (k,)
                for a in js:
                    for g in ks:
                        for field, x in enumerate(entries(i, a, g)):
                            if x:
                                ix = min(i, K if field == 0 else J)
                                masses[field][ix] += x
            if j == J or k == K:
                # For i>=17 only the two nonscalar fields need tails.
                m = sqrtup(F(2 * k + 1, 2) if j == J else F(2 * j + 1))
                for f, hi, mul, coef in (
                    (0, K, 1, F(6, 294)),
                    (1, J, F(".006"), F("1.021")),
                ):
                    tail = mul * (
                        F("1.021") * F(".372")
                        + F(".118") * F(".743")
                        + frac(b) * coef * F(m, S)
                    )
                    masses[f][hi] += tail**2
            for r, mass in zip(rows, masses):
                for i, v in mass.items():
                    if v:
                        r[i].append((j, k, sqrtup(v)))
    return rows[0], rows[1], rows[2][3], rows[3][3]


@lru_cache(None)
def diagonal(i):
    c = i * (i + 1) - 6
    return top(F(c * 9 + 30, 14 * (c - 6))), sqrtup(
        F(720 * c * c, k2(i) * (c - 6) ** 2)
    )


def apply(row, x, w):
    return ceildiv(sum(x[j] * w[k] * c for j, k, c in row), S * S)


def cap(s0, s, z0, z, ops):
    f, t, d, u = ops
    residual = root(N * N - s0 * s0 - z0 * z0)
    x = [0, s, residual, z] + [residual] * (J - 3)
    # First bound on h, then ordinary derivative estimates.
    h = mult(N, top("3.112"))
    for _ in range(8):
        den = S - mult(h, top(F(9, 14))) - mult(N, top(".372"))
        h = min(
            h,
            mult(residual, top(".8")) + ceildiv(3 * mult(top(".743"), N) ** 2, 8 * den),
        )
    den = S - mult(h, top(F(9, 14))) - mult(N, top(".372"))
    delta = ceildiv(3 * mult(top(".743"), N) ** 2, 8 * den)
    a = ratio(
        mult(top("1.35"), N), S - mult(top(".75"), residual) - mult(top("1.4"), delta)
    )
    b1 = ratio(mult(top("1.06"), N), S - mult(top(".98"), h))
    # Coupled bounds on v_4 and the remaining mode norm.
    den = S**4 - a * a * b1 * b1
    first = root(ceildiv(a * a * S * S * (S * S + b1 * b1), den))
    rest = root(ceildiv(b1 * b1 * S * S * (S * S + a * a), den))
    v = norm([first, rest])
    w = [0, 0, 0, S, first] + [rest] * (K - 4)
    # Descending bounds for every actual solution in the box.
    for _ in range(24):
        hm = min(h, apply(d, x, w))
        for i in VS:
            den = S - mult(hm, diagonal(i)[0])
            w[i] = min(w[i], ratio(apply(f[i], x, w), den))
        den = S - mult(hm, top(".75"))
        w[K] = min(w[K], ratio(mult(mult(top(".67"), N), norm([S, v])), den))
        v = min(v, norm(w[4:]))
        hp = apply(d, x, w)
        den = S - min(mult(top(".6"), mult(N, v)), apply(u, x, w))
        for i in XS:
            a = apply(t[i], x, w)
            if i >= 4:
                a += mult(mult(hp, w[i]), diagonal(i)[1])
            x[i] = min(x[i], ceildiv(z * a, den))
    return x, w


def chart(x, w, ops):
    f, t, d, u = ops
    # Enlarge all captured coordinates, then certify strict invariance.
    for i in VS:
        w[i] += S // 100000
    for i in XS:
        x[i] += S // 100000
    for _ in range(100):
        hp = apply(d, x, w)
        den = S - apply(u, x, w)
        assert den > 0
        old = x + w
        for i in VS:
            a = apply(f[i], x, w) + mult(mult(hp, w[i]), diagonal(i)[0])
            if w[i] <= a:
                w[i] = a + S // 100000
        for i in XS:
            a = apply(t[i], x, w)
            if i >= 4:
                a += mult(mult(hp, w[i]), diagonal(i)[1])
            a = ceildiv(x[3] * a, den)
            if x[i] <= a:
                x[i] = a + S // 100000
        if old == x + w:
            break
    else:
        raise AssertionError((x, w))
    a = hp + sum(mult(sqrtup(F(2 * i + 1)), x[i]) for i in range(1, J))
    slope = ratio(mult(x[3], norm(w)), den)
    M = 26 * S // 10
    assert a + mult(mult(top(".409"), slope), S + mult(top(F(5, 14)), M)) < M, (
        "M",
        a,
        slope,
        x,
        w,
    )
    return (
        hp,
        norm(x),
        norm(w[4:]),
        slope,
        mult(top(F(9, 14)), hp) + mult(top(".372"), norm(x)),
    )


def main():
    check_constants()
    ops = operators()
    limits = []

    def cover(s0, z0, step):
        if s0 * s0 + z0 * z0 > N * N:
            return
        try:
            x, w = cap(s0, s0 + step, z0, z0 + step, ops)
            limits.append(chart(x, w, ops))
        except AssertionError:
            if step <= S // 3200:
                print("Unresolved", s0, z0, step)
                raise
            assert step % 2 == 0
            half = step // 2
            for i in (0, half):
                for j in (0, half):
                    cover(s0 + i, z0 + j, half)

    cover(0, 0, N)
    worst = tuple(map(max, zip(*limits)))
    assert len(limits) == 104
    assert all(
        v < top(c) for v, c in zip(worst, (".212", ".457", ".617", ".467", ".301"))
    )
    print("PASS", len(limits), "closed boxes, radius", F(N, S))
    print(
        "Upper bounds in 1e-9 units for |h|, ||N||, ||v||, |z| ||w||/|d|, ||nu||_infty",
        *worst,
    )
    assert frac(b) * F(26, 10) < 1
    threshold = F(N, S) * frac(b) * F(3, 14)
    assert threshold == F(3, 98)
    assert F(3749, 21600) * F(".0734") ** 2 < threshold**2
    assert F(7793, 54000) * F(".0805") ** 2 < threshold**2
    print("PASS order-zero attachment at sd(G) <= 3/98")
    print(
        "PASS range .0734 for either orientation and .0805 for nonnegative oriented moment"
    )


if __name__ == "__main__":
    main()
