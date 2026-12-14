"""Algebra and rational margins in EFFECTIVE_ENDS.md."""

from fractions import Fraction as Q
from math import comb

import sympy as s

if not __debug__:
    raise RuntimeError("Use assertions.")


def positive_on_half(expr, a):
    """Check strict positivity on [0,1/2] using Bernstein coefficients."""
    p = s.Poly(expr, a)
    n = p.degree()
    for i in range(n + 1):
        assert (
            sum(p.nth(j) * comb(i, j) / (2**j * comb(n, j)) for j in range(i + 1)) > 0
        )


a, B, d, lam, x = s.symbols("chi B d lambda X")
m = (1 + a) / 3
u0 = (1 - 2 * a) / 3
g = u0 + a * B
k = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
p = a**2 * (1 + d) + 2 * g * (1 - g)
F = s.cancel((2 * g * p * (a**3 * lam + 2 * (1 - g) * (p - g)) - k) / a**2)
o = {B: 0, d: 0, lam: 0}
fb = s.factor(F.diff(B).subs(o))
fd = s.factor(F.diff(d).subs(o))
assert F.subs(o) == 0 and s.Poly(F, a, B, d, lam).total_degree() <= 10
assert sum(abs(c) for c in F.as_poly().coeffs()) < 600
assert s.Poly(F, B, d, lam).total_degree() <= 6
positive_on_half(fb - s.Rational(3, 10), a)
positive_on_half(s.cancel(fd / (1 - 2 * a)), a)
positive_on_half(s.cancel((fb - 4 * fd) / a), a)
assert s.expand(p.subs(o) - (2 - a) ** 2 / 9) == 0
assert s.expand((p - g).subs(o) - (1 + a) ** 2 / 9) == 0
assert 600 * 2 * Q(10, 3) < Q(10**5, 2)
print("PASS regular-axis polynomial, derivative and fixed-K tangent")

M = 10**220
y = Q(1, 10**30)
assert Q(10, 3) * Q(11, 10) ** 2 / Q(9, 10) ** 3 < 6
assert 2 * 6 * 2 < 1000
assert Q(1, 4000) == Q(1, 2) ** 2 / 1000
assert 4 * 10**63 < 10**73
assert 4000 * 10**64 < M
assert 10**64 < 10**146
assert 3 * 4000 * (4 * 10**63) ** 5 < M**2
assert 10**3 * 10**60 < M
assert 2 * 10**6 + 10**5 < M
print("PASS initial layer and two-way oscillator energy margins")

t = s.Symbol("t")
L = x * ((1 - x) ** 2 + 3 * B * x + d * x**2)
f = B - 1 + (1 + d) * x
G = m + a * f
assert s.expand(L.diff(x, 2) - 2 - 6 * f) == 0
Pw = 2 * G * (1 - G) + a**2 * (L.diff(x) * f.diff(x) - a * L * f.diff(x) ** 2 / G)
U1 = 2 * f.diff(x) / G + Pw.diff(x) / (a * Pw)
U2 = (
    2 * f.diff(x) / G
    + (
        2 * (1 - 2 * G) * f.diff(x)
        + a
        * (
            L.diff(x, 2) * f.diff(x)
            - a * L.diff(x) * f.diff(x) ** 2 / G
            + a**2 * L * f.diff(x) ** 3 / G**2
        )
    )
    / Pw
)
assert s.cancel(U1 - U2) == 0
assert s.expand(L.subs(o).subs(x, 1 - t) - t**2 * (1 - t)) == 0
assert s.expand(L.diff(x).subs(o).subs(x, 1 - t) + t * (2 - 3 * t)) == 0
assert (1 - y) ** 2 * (1 - y - Q(3, 4)) > Q("0.24")
assert (2 - 3 * y) * Q("0.24") / 2 > Q("0.1")
assert 10**8 * 10 * y < Q("1e-20")
assert 5 * y > 0 and 9 * y < Q("1e-25")
print("PASS double-end cut, radial transversality and graph slope")

# Exponents for M >= 10^220. Threshold time gives exp(-T/2)<=M^-500.
assert 60 - 110 + 15 < -20 and 15 - 130 < -110
assert 15 + 60 + 15 - 130 < -20
assert 1 - 500 < -490 and 80 - 490 < -145
assert 80 + 84 + 1 - 500 < -330
assert 5 * y / 2 > Q("1e-30") and 2 * 2 * 10 * y < Q("1e-28")
assert 1 + 5 - 500 < -480 and 2 + 5 - 480 < -450
assert 10**30 * 10**30 < M
print("PASS matching contraction and angular derivative margins")

# Stable central scalar and derivatives.
s0 = Q("1e-5")
assert 50 * s0 < Q("0.01")
assert Q("0.001") * 4 + Q("1e-20") < Q("0.1")
assert Q(3, 4) * Q(1, 2) * s0**3 * Q("0.08") ** 2 / 12 > Q("1e-21")
assert 2 * 10**4 * 10**6 < 10**11
assert 2 * 10**11 * 10**25 < 10**38
assert 10**38 < M
print("PASS central scalar lower bound and radial dominance")
