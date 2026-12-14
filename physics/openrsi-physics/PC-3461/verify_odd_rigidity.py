"""Rational comparisons for ODD_RIGIDITY.md. Requires Python 3.9+."""

from fractions import Fraction as Q
from math import factorial, comb, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions.")


def exp_lower(y):
    return sum(y**j / factorial(j) for j in range(40))


def sqrt_up(y):
    return Q(1 + isqrt(y.numerator * 10**24 // y.denominator), 10**12)


# n abbreviates the lower bound on the Legendre degree l.
n = Q(200)
log = Q("6.4")
b = Q(10, 3) / n**2
s = Q(".155")
H = Q(".982")
lo, hi = Q(".83"), Q("1.2")
a1, a2 = Q("1.334"), Q(".668")
q = Q("1.08")
eta = Q("2.5")
energy = Q("5.04")
assert (1 - b) ** 3 / 27 * Q(4, 3) * Q("1.08") > Q(".05127")
assert Q("1.05") * Q(".45") ** 2 > 3 * Q("1.08") ** 2 * Q(".03")
assert 4 * Q("1.05") ** 2 > 3 * Q("1.08") ** 2
assert 3 * a1 * eta / 2 < energy
assert b**2 * 2 * log < Q(".0001")
assert (1 - q * s) / (1 + b * b * 2 * log) > lo and (1 + q * s) / H < hi
assert 2 * q / H < Q("2.2")
assert Q("1.59") ** 2 > eta and Q("1.74") ** 2 * lo > eta
assert Q("1.6") ** 2 * (1 - b) > eta
assert 2 * (1 + 2 * b) / 3 < a2 and (10 + 8 * b) / 3 < Q("3.34")

# Potential, fourth moments and harmonic sum.
anum = Q("2.625") + q * q + Q(".0002")
assert anum / H**2 < Q("1.99") ** 2 and anum / (H * lo) < Q("2.17") ** 2
assert Q("1.99") ** 2 * hi / lo**2 < Q("2.63") ** 2
assert Q("2.63") ** 2 * Q(2, 3) < Q("2.15") ** 2
assert Q("2.17") * Q("4.5") * Q(35, 6) < 57
assert n * (n + 1) * b**2 * 2 * log < Q(".004")
assert Q("1.001") * (2 * n - Q(".004")) > 2 * n
assert Q("1.001") * (1 + Q(".7") / 6) / 2 < Q(".56")
assert Q("2.8") ** 6 < 600  # e < 2.8 by a geometric series from 1/3! onwards
assert exp_lower(Q(".7")) > 2 and exp_lower(Q("6.4")) > 600
assert exp_lower(Q("8.01")) > 3000
assert 57 * sqrt_up(log) * s * Q(".56") * log / n < Q(".41")
assert Q("1.0001") / (1 - Q(".41")) < 2
assert (Q("1.73") * Q(10, 3)) ** 2 * 2 < (2 * 57) ** 2
print("PASS potential, kernel and preliminary gap estimates")

# The two scalar projections.
assert Q("2.5") + Q(".3") * 2 * energy < 6
assert (Q(".3") * q) ** 2 * Q("2.1") * energy / lo < Q("1.17") ** 2
assert Q("3.01") * energy / lo < Q("4.3") ** 2
assert Q("2.2") ** 2 * Q("4.3") ** 2 / (lo**3 * 3) < Q("7.25") ** 2
assert eta * (1 + 1 / lo) * b * sqrt_up(2 * n + 1) < Q(".05") * n
assert Q("2.13") ** 2 * 2 > 9
assert 1 + 122 / n + (16 * log) ** 2 * Q("1.6") * b * s < Q("2.1")
assert (1 + Q("1.3") * sqrt_up(1 / n)) / (1 - Q("2.5") / n**2) < Q("1.1")
assert Q("0.25") + Q("1.3") ** 2 * n * Q("1.6") * b * s / lo < Q(".52") ** 2
assert 6 / (lo * H) + 17 * Q("2.63") * Q(".578") / (lo * H) < 40
assert Q(".578") ** 2 * 3 > 1
assert Q("2.15") * Q(".52") * sqrt_up(energy / (lo * H)) < Q("2.8")
assert Q(35, 6) * (1 + Q("2.2") * Q("1.6") / lo) < 31
assert Q("1.0001") * Q(35, 4) * Q("2.15") ** 2 < 42
assert 125 * eta * Q(10, 3) / lo < 1300
assert 1 + q * s < hi
for N, L, goal in [(n, log, Q(".90")), (Q(1000), Q("8.01"), Q(".99"))]:
    m = 57 * sqrt_up(L)
    p = 27 * sqrt_up(L)
    B = Q(10, 3) / N**2
    assert (Q("4.5") * L + Q("2.25")) / N + 3 / N**2 < Q(".18")
    assert 117 * N + Q(35, 6) + p * sqrt_up(2 * N + 1) < 125 * N
    assert (
        44 * a1 / (3 * H)
        + Q("1.3") * energy / lo / H * sqrt_up(1 / N)
        + Q("2.8") * Q(".578")
        + Q("1.74") * (N + 1) * m / (H * N**2)
    ) < 25
    shift = (
        1 - 6 * B - Q("1.17") * sqrt_up(B) - Q("2.13") * Q("7.3") * sqrt_up(1 / N**3)
    )
    residual = (31 + 42 + 1300 / N + 25 * p + Q("2.1") * m**2 * Q(".56") * L / N) / (
        N**2 * (1 - B)
    )
    assert shift - residual - Q(35, 6) / N**2 > goal
    print(f"PASS projected coefficient > {goal} starting at l = {N}")

# Central binomial ratios a_i^2 (3.14 i + .79) <= 1
# and a_j^2 (3.145 j) >= 1 above the starting indices i=100 and j=300.
p, h = Q("3.14"), Q(".79")
assert Q(comb(200, 100), 4**100) ** 2 * (100 * p + h) < 1
assert p < 4 * h and (p - 4 * h) * 100 + p - 3 * h < 0
assert Q(comb(600, 300), 4**300) ** 2 * 300 * Q("3.145") > 1
cases = [(200, Q("4.55"), Q(".9"), 270), (1000, Q("4.53"), Q(".99"), 220)]
for N, C, d, cap in cases:
    assert (
        Q("4.34") ** 2 * (2 + Q(1, N)) ** 3 * Q("4.7175") / (9 * Q("1.57") ** 3) < C**2
    )
    assert C * Q("1.74") / d < 10
    assert C / (d * N**2) < Q(".001")
assert 13 / ((1 - 2 / n**2) * (3 - 8 / n**2)) < Q("4.34")
print("PASS global confinement")

# From weak to strong norms.
s = Q(".000018")
L = Q(".99995")
assert 100 / n**5 < s**2 and 100 / (9 * n) < Q(".236") ** 2
assert 1 - Q("2.2") * s > L and 1 - q * s > L
assert Q("1.59") ** 2 * L > eta
assert 1 + eta * b + Q("2.2") * Q("1.6") < 5
assert (Q("3.34") * Q("1.59") + a1 * 8 + energy * b * s) / L < 17
assert 17 / L**2 < 18
assert (2 + 2 * Q(".7") + Q(".7") ** 2) / 4 < 1
assert (3 * 18 + 2 * 30 * b + Q("7.5") * b**2 * s) < 55
assert 55 * s < Q(".001")
assert 2 * 18**2 + a1 * 55**2 + a2 * 55**2 + Q("7.5") * a2 < 10000
assert (
    sum(
        comb(4, j)
        * Q("1.35") ** (4 - j)
        * Q(".5") ** j
        * factorial(j)
        / Q(".999") ** (j + 1)
        for j in range(5)
    )
    * Q("1.01")
    < 64
)
assert 6 * 80000 < 700**2
assert 2**3 * 8**4 < (14 * L) ** 4
assert 8 * b + 14 * (88 * b + 700 * sqrt_up(s)) < 50
assert Q("1.59") * b + 14 * (Q("3.34") * Q("1.59") + a1 * 44 + 700 * sqrt_up(s)) < 1000
assert 3050 * s < Q(".055")
assert (1 - Q(".055")) * Q("2.84") ** 2 / 2 > Q("3.75")
assert Q("2.84") + 3 * Q("1.59") < Q("7.7")
assert (
    2
    * (
        Q("3.34") * Q("1.59")
        + a1 * Q("7.7")
        + Q(".019") * Q("1.59")
        + a1 * Q(".056") * Q("2.84")
    )
    / L
    < 34
)
assert eta * b + 4 * Q("1.59") * 34 < 225
assert 15 * sqrt_up(b) < Q(".14")
assert 15**2 < 12**2 * 3
assert (
    Q("1.01") * (2 * Q(".14") * Q("1.59") + a1 * 51 * Q("2.84") + a2 * 101 * 21)
    + a2 * Q("7.5") * b
    < 1950
)
assert 2 * (2 * Q("7.7") + 1950 * Q(".236")) / L < 1000
assert Q("7.7") ** 2 + 4 * Q("7.7") * 1000 < n**2
assert Q("7.7") ** 2 < 8**2 * L
assert (2 * Q("7.7") ** 2 + 6 * 50 * Q(".236")) / L**2 < 15**2
assert energy / (3 * L**2 * (1 - Q(".14") * s)) < 4
print("PASS phase input norms")

# Size of the gain from the squared projections.
assert (2 * n * b + 3 * Q(".14") + Q("7.5") * b**2 * s) * s < Q(".001")
assert 6 * sqrt_up(401) / (L * L) + Q("2.15") * 15 < Q(".005") * (200**2 - 3)
assert L * Q(".999") * (15 - 12 * Q(".005") * Q(".001")) > Q("14.95")
for N, C, d, cap in cases:
    assert Q(100, 9) * (Q("7.5") * C / d) ** 2 < 4 * Q("14.95") * cap
print("PASS explicit logarithmic gain bounds")


# Independent finite check of (7) in the unnormalized Legendre basis.
# For G=P_l-h, solve (1-X^2)r' - 3Xr = G. Then T G = -Xr.
# Polynomial coefficients below are in order of increasing degree.
def multiply(p, q):
    result = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    result[i + j] += a * b
    return result


def mean_polynomial(p):
    return sum(p[i] / (i + 1) for i in range(0, len(p), 2))


def check_diagonal(degree):
    lam = degree * (degree + 1)
    E = lam - Q(8, 3)
    c = Q(comb(degree, degree // 2), 2**degree)
    h = -2 * c**2 / ((degree - 1) * (degree + 2))
    f = [Q(0)] * (degree + 1)
    f[0] = (-1) ** (degree // 2) * c
    for j in range(0, degree, 2):
        f[j + 2] = f[j] * (j * (j + 1) - lam) / ((j + 1) * (j + 2))
    assert sum(f) == 1
    moment = mean_polynomial(multiply(f, multiply(f, f)))
    assert moment == c**3 / (
        (3 * degree + 1) * Q(comb(3 * degree, 3 * degree // 2), 2 ** (3 * degree))
    )
    df = [j * (j - 1) * (j - 2) * f[j] for j in range(3, degree + 1)]
    p = multiply(multiply(df, df), [1, 0, -3, 0, 3, 0, -1])
    f[0] -= h
    xr = [Q(0)] * (degree + 3)
    for j in range(degree, 0, -2):
        xr[j] = ((j + 1) * xr[j + 2] - f[j]) / (j + 2)
    assert xr[2] == f[0]
    potential = [-35 * (g / 6 + r / 2) for g, r in zip(f, xr)]
    diagonal = mean_polynomial(multiply(p, potential)) / mean_polynomial(p)
    gain = Q(13 * lam - 8, (lam - 2) * (3 * lam - 8)) * (2 * degree + 1) * moment
    assert diagonal - E * h == E * gain


for degree in [*range(4, 22, 2), 200]:
    check_diagonal(degree)
print("PASS independent exact diagonal tests, even l from 4 to 20 and l = 200")
