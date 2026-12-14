"""Exact algebra and scalar margins for EFFECTIVE_AFFINE.md."""

from fractions import Fraction as R
from math import factorial

import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions.")

# Distances and relative angular error.
x, z, t, G, b, f, p, v, Q, r = s.symbols("x z t G b f p v Q r")
assert (
    s.expand((1 + 2 * z) ** 3 * (1 - z) - 1 - (5 * z + 6 * z**2 - 4 * z**3 - 8 * z**4))
    == 0
)
assert 5 - 4 * R(1, 2) ** 2 - 8 * R(1, 2) ** 3 > 0  # 0 <= z <= 1/2
A = (1 - x**2) * (1 - t * x)
assert s.expand(s.diff(A, x, 2) - (-2 + 6 * t * x)) == 0
for sign in [-1, 1]:
    assert s.expand(s.diff(A, x).subs(x, sign) + 2 * sign * (1 - t * sign)) == 0
# Energy after integrating Q' p p' by parts.
V = (16 * G - 2) / Q - 2 * (r / Q) ** 2
after = Q * v * v + r * r * p * p / (4 * Q) - V * Q * p * p - (6 * G - 2) * p * p / 2
assert s.cancel(after - Q * v * v - (3 - 19 * G + 9 * r * r / (4 * Q)) * p * p) == 0
# D'' and both jet identities.
D2 = -2 + 6 * t * x + 6 * f
g = (1 - b) / 3 + b * (t * x + f)
assert s.expand(b * D2 - (6 * g - 2)) == 0
assert s.expand(10 / s.Integer(3) + 14 * b * D2 / 3 - (28 * g - 6)) == 0
assert s.expand(28 * G - 6 - 3 * (6 * G - 2) - 10 * G) == 0
w1, w2, w1e, w2e, q1, h = s.symbols("w1 w2 w1e w2e q1 h")
# Differentiate the Wronskian for coefficient h = E + 14D''/3.
Wr = Q**4 * (w1 * w2e - w2 * w1e)
dWr = s.diff(Wr, Q) * q1 + s.diff(Wr, w1) * w2 + s.diff(Wr, w1e) * w2e
dWr -= s.diff(Wr, w2) * (4 * q1 * w2 + h * w1) / Q
dWr -= s.diff(Wr, w2e) * (4 * q1 * w2e + h * w1e + w1) / Q
assert s.expand(dWr + Q**3 * w1 * w1) == 0
print("PASS energy substitution, mode and jet identities, spectral Wronskian")

# Exponential arithmetic: u=exp(N), N = n+1 >= 1. Compare exponents
# of u using u>2, 10<u^2.5 and N<=u. M = u^m.
m = 10**6
assert sum(R(5, 2) ** j / factorial(j) for j in range(10)) > 10
pi2 = R(22, 7) ** 2
assert pi2 < 10
# With b <= 1/(100N²), and N^2 sqrt(d) <= u^(2-40m)<10^-10.
eps = R(1, 10**10)
assert 2 - 40 * m < -25
assert (R(2, 100) + 12 * eps) * pi2 - R(10, 3) + (
    R(76, 3) + 72
) / 100 + 432 * eps + 76 * eps + 108 * 3 * eps < 0
# After this comparison, log(1/b) < log(100)+2log N <= 5N,
# since 2log N <= 2(N-1). For y >= u^(-m/2), the ratios
# 12d/(by) and 36d/(5y sqrt(b)) are below .001.
assert 5 + 5 - 80 * m + m // 2 < -10
chi = R("0.0001")
assert R(1, 4) / (1 - chi) < R(".251")
assert R("1.99") * (1 - chi) - R(".001") > R("1.98")
assert 2 * R("1.01") + R(".001") < R("2.03")
assert 2 * R("1.01") + 2 + R(".001") < R("4.03")
assert 16 * ((1 - chi) * R(".99") - R(1, 3)) > R("10.4")
for B in (0, R(".251")):
    assert (R(10, 3) + R("10.4") * B) / R("2.03") - 2 * B * (
        R("4.03") / R("1.98")
    ) ** 2 > R(".8")
assert 16 / R("1.98") < 9 and pi2 / 25 + R(".251") / 4 - R(".8") + R(".001") < 0
assert m // 2 > 5 + 5
print("PASS oscillation tests for both mean slope and extreme tilt")

# log(1/chi)<=15N, 1/sqrt(b)<=10N. Remaining scalar margins.
assert 10 + 5 == 15 and (2 + 10) * 10 + 5 < 130 and 30 + 5 + 15 <= 50
assert 12 * R(1, 2**100) + 18 * R(1, 2**100) < R(".1")
assert m - 15 > 100 and 80 * m - 5 - 15 > 100
assert R(1, 2) - R(".1") > R(1, 3) and 4 + R(".1") < 5
assert R(10, 3) + 1 + R(14, 3) * (4 + 12) < 100
volterra = R(100 * 5**3 * 3**4, 4)
assert volterra < 10**6
amp = 1 / (1 - R(1, 10**6))
assert amp < R("1.01") and amp * (1 + R("1.42")) < 4
assert R("1.42") ** 2 > 2
assert 1 + 4 * 7 * 3 < 100 and 3 * 100 + 1 < 400
growth = 400 * 130 + 100 * 50
assert growth == 57000 and growth + 15 + 5 + 15 + 10 < m
# Endpoint and determinant lower bounds.
bump = x**2 * (1 - x) ** 2
assert s.integrate(bump, (x, 0, 1)) == s.Rational(1, 30)
assert s.expand(s.diff(bump, x, 2) - 12 * (x - s.Rational(1, 2)) ** 2 + 1) == 0
assert R("0.6") - R(2, 10**12) > R(".5")
assert 8 + 5 + 3 * 50 < m and 4 * 50 + 11 < m
assert R(1, 8) * R(1, 6) ** 3 > R(1, 10**4)
assert 10**4 < 2**20 and 20 < m
print("PASS regular half-solutions, mean-to-amplitude and determinant margins")

# Costs in powers of M for the analytic iterations.
assert m > 100 and 8**2 < 2**m
assert 2 + 1 + 1 + 1 < 6  # |det|<=M² and two Cauchy derivatives, including constants
assert 6 + 4 - 14 == -4 and 6 + 4 - 26 == -16
assert 5 + 26 + 1 < 33 and 33 - 40 < 0 and 5 - 40 < -30
assert 1 - 80 < -40 and 6 - 80 < -30
assert 40 + 1 < 42 and 40 + 30 + 1 < 73 and 73 - 79 == -6 and 42 - 79 == -37
assert R(1, 7) - R(4, 70) > R(".08")
# 1/b <= u^5 < M. The positive left-end variation dominates.
assert -31 - 2 > -37 and 2**4 > 10
assert R(1, 10) - R(1, 100) > R(1, 100)
print("PASS both contractions, positive endpoint path and affine separation")

# At arbitrary tilt the affine axis polynomial agrees identically.
mu, a = s.symbols("mu a")
aff = 8 * mu * (1 - 2 * mu) * (mu**2 - a**2) * ((1 - mu) ** 2 - a**2)
ga = mu - a
ka = 2 * (1 - 3 * mu + a)
pa = ka * a + 2 * ga * (1 - ga)
assert s.expand(aff - 4 * ga * pa * (1 - ga) * (pa - ga)) == 0
assert (
    s.expand(
        aff.diff(mu) / 8
        - (1 - 4 * mu) * (mu**2 - a**2) * ((1 - mu) ** 2 - a**2)
        - 2 * mu * (1 - 2 * mu) ** 2 * (a**2 + mu * (1 - mu))
    )
    == 0
)
assert (
    s.expand(
        aff.diff(a) + 16 * mu * (1 - 2 * mu) * a * ((1 - mu) ** 2 + mu**2 - 2 * a**2)
    )
    == 0
)
assert 2 * R(1, 7) * R(1, 3) ** 2 * R(1, 7) * R(2, 3) > R(".001")
assert 16 * R(1, 7) * R(1, 3) * (R(2, 3) ** 2 - 2 * R(".34") ** 2) > R(".1")
assert 1 - 79 + 73 < -4 and -35 - 1 > -37
# |K| < M on complex chart, and derivative bounds for the affine polynomial.
pm = 20 * 10 + 2 * 5 * 6
assert 2 * 5 * pm * (20**2 + 2 * 6 * (pm + 5)) < 2**40
for var in (mu, a):
    assert sum(map(abs, aff.diff(var).as_poly().coeffs())) < 1000
# Center interval: sign of the ratio comparisons after t is factored.
for poly in [
    (1 + 10 * t) * (1 - t) ** 3 - (1 + t) ** 4,
    (1 - t) ** 4 - (1 - 10 * t) * (1 + t) ** 3,
]:
    co = s.Poly(s.cancel(poly / t), t)
    assert co.eval(0) > 0 and co.count_roots(0, s.Rational(1, 100)) == 0
assert R(28 * 3, 28) + 10 < 20 and 20 / (1 - R(".2")) < 30
assert 3 * 3 * 4 < 100 and R(8, 5**3) * R(2, 3) ** 2 * R(1, 3) > R(".001")
assert 21 * R(5, 2) + 4 < m
print("PASS unrestricted affine tilt comparison and fixed-angular-level path")

# Slope-only consequences of the two tests in section 1.
eps = R(1, 10**5)
assert (R(2, 100) + 12 * eps) * pi2 - R(10, 3) + (
    R(76, 3) + 72
) / 100 + 432 * eps + 76 * eps + 108 * R(".009") < 0
assert 8 * eps < R(".009") ** 2
assert 12 * R("5e-7") / R(".01") <= R(".0006")
assert 36 * R("5e-7") / (5 * R(".01")) <= R(".00036")
print("PASS unconditional slope tests for mean absolute warp error")
