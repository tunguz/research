"""Algebra and rational margin checks for effective_interior.md."""

from fractions import Fraction as Q
from math import factorial
import sympy as sy

if not __debug__:
    raise RuntimeError("Enable assertions.")


def exp_upper(x):
    """Positive exponential series, with the tail bounded geometrically."""
    n = 32
    return sum(x**j / factorial(j) for j in range(n)) + (
        x**n / factorial(n) / (1 - x / (n + 1))
    )


def exp_lower(x):
    return sum(x**j / factorial(j) for j in range(48))


a = sy.Symbol("chi", positive=True)
m = (1 + a) / 3
K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
k = sy.sqrt((40 - 35 * a) / (12 * a))
assert sy.simplify(-K.diff(a) - 8 * a * (2 - a) * (1 + a) ** 2 * (5 - 4 * a) / 243) == 0
assert Q(8 * 3 * 3, 2 * 243) > Q(".1")
assert sy.simplify(k.diff(a) * k + 5 / (3 * a**2)) == 0
M = 10**220
# Disk radius <= M^-4; M >= chi^-5. Relative change is < M^-3.
small = Q(1, M**3)
ga, om, mmax, mmin = map(Q, (".71", "1.36", ".501", ".333"))
assert (1 + small) / 2 < ga**2
assert (40 - 35 * (1 + small) / 2) / 12 > om**2
assert (40 + 35 * small) / 12 < 4
assert (1 - small) / 3 > mmin and (3 + small) / 6 < mmax
assert Q(5, 3) / om / (1 - small) ** 2 < 10
assert 10 < M  # 10 chi^(-3/2) M^-4 < M^-2
assert 6 - 8 * mmax > Q("1.99")
assert 2 * (1 - mmin + small) < Q("1.34")
assert Q(2, 3) * (1 + small) < Q(".67")
assert 1 + (5 * ga / (2 * om)) ** 2 + (10 * mmax / om) ** 2 < 25
assert 1 + (ga / (4 * mmin)) ** 2 + (2 / (10 * mmin)) ** 2 < 4
assert 1 + (25 * ga / (4 * om)) ** 2 + Q(9, 4) < 16
assert Q(25, 16) + (25 * ga / (8 * om)) ** 2 < (Q("2.41") - Q(1, 4)) ** 2

# Larger shell box, radius 20h with h <= 10^-8.
al, be = Q("1.34"), Q(".67")
assert 6 * mmax * 20**2 + al * 80**2 + be * 100**2 < 20000
assert 2 * mmax * 20**2 + al * 80**2 < 10000
assert 2 * mmax * 20 < 21 and al * 80 * Q("1.01") < 170
assert (ga * al + 1 + 2 * ga * 3) / (4 - 2 * mmax) < 3
assert (al * Q("1.5") + ga * 3 * 3 + 1) / Q("1.99") < 6
assert (3 * 20**2 + 3 * ga * 20 + ga**2 + 20000) / 2 < 11000
assert (
    ga * 170 + ga**4 * 20**3 * Q("1e-8") + ga**3 * 3 * 20**2 + 2 * 21 * 3
) / 2 < 2000
assert (al * 11000 + ga * 3 * 2000 + 10000 + ga**2 * 20**2) / Q("1.99") < 30000
assert 3000 * Q("1e-8") < 1
assert 3 * 50**2 + 3 * ga * 50 + ga**2 < 10**4
print("PASS angular change of variables, shell inversion and matrix bounds")

B, t0, r = Q("1e-22"), Q("1e-25"), Q(".49")
assert 1 / r + 1 < 4
assert Q("2.41") * Q("1.4") + Q(1, M**2) + 4 * 10**7 * B < Q("3.5")
assert exp_upper(Q("3.5")) < 40
assert 8 * t0 + 4 * 500 * B < 10**6 * B
assert 4 * t0 + 8 * 10**6 * B**2 < B
assert 80 * t0 + 160 * 10**7 * B**2 < B
j = Q("1e-20")
assert Q(4 * 1000, 2 * 10**6) < Q(".01")
assert 2 * 4 * 10**6 * j < Q(".01")
assert 40 * 4 * 10**7 * j / r < Q(".01")
assert 8 * 4 * 10**6 * B < Q(".01")
assert B < exp_lower(r * 100) * t0
assert 3 * 2 * t0 < 10 * t0
assert 3 + 40 + 1 < M
print("PASS complex transfer weights, terminal comparison and Cauchy margin")

# Real reference at the outgoing axis.
assert 600 * 100 * Q(1, M**4) < Q(".001")
assert 6 / (1000 * (1 - small)) < Q(".007")
assert 2 * 4000 + 1 < 10**5
assert 10**5 * Q(1, 10**146) < Q(".01")
# Exponent arithmetic includes slack of at least one factor M.
assert 10 + 4 + 1 <= 16
assert 16 + 16 + 60 + 1 < 100
assert max(100, 5 + 80) + 1 <= 101
assert 101 + 2 + 1 <= 104 and 80 + 104 + 1 <= 186
assert max(5, 101) + 1 <= 103
assert max(186, 103) + 1 <= 187
assert 187 + 1 < 300
print("PASS outgoing graph and derivative exponents")

# For T >= 100, exp(T/5) > 1+T by comparison with the quadratic term.
assert Q(100**2, 50) > 101 and Q(2 * 100, 50) > 1
assert Q(300, 1000) + Q(1, 5) == Q(1, 2)
assert exp_lower(Q("2.31")) > 10
assert 5000 * (220 * Q("2.31") + 10 * 10**16) < 6 * 10**20
assert exp_lower(Q(3)) > Q(1024, 81)
assert 5000 * (220 * Q("2.31") + 10 * 3) < 10**14
print("PASS cut threshold and angular endpoint margins")

# Holomorphic chart radii and the two-variable Cauchy estimates.
assert sum(abs(c) for c in sy.Poly(K.diff(a, 2), a).all_coeffs()) < 10**4
assert M**3 > 10 * (5000 + Q(1, M**2))
assert 6 * 3**5 < M**2
assert 16 < M ** (40 - 36)
assert 2 < M ** (55 - 40 - 12)
assert 16 < M ** (120 - 110)
# Physical chart substitutions invert K, including as chi tends to 1/2.
assert sy.expand(4 * m**3 * (1 - m) ** 2 * 2 * (1 - 2 * m) - K) == 0
print("PASS cut chart inversion, angular root and differential bounds")
