"""Exact polynomial and scalar checks for ORDER_LENGTH.md."""

from fractions import Fraction as F
from math import factorial

import sympy as s


def positive(p, lo, hi):
    poly = s.Poly(p, g, domain=s.QQ)
    assert poly.eval(lo) > 0 and poly.eval(hi) > 0
    assert poly.count_roots(lo, hi) == 0


g, n = s.symbols("g n")
R = s.Rational
K, Kstar = R(26, 625), R(32, 729)
m = R(12, 41)
K2 = 8*m**3*(1-m)**2*(1-2*m)
assert K2 > K > Kstar*R(49, 50)**3
assert (3*R(23, 60)-1)**2 > R(1, 50)
assert R(4, 9)*R(23, 60)**2 < R(1, 15)

D = 6*g + 1/(15*g**3) + 225*K*g**3 - 4
positive(s.cancel(D*g**3), 0, 1)
gc = R(73, 175)
assert R(25, 4)-R(35, 4)*gc == R(13, 5)
positive(s.cancel(g**3*(4-6*g-2/(15*g**3)+225*K*g**3)), gc, 1)
positive(s.cancel(g**3*(R(50, 45)*D-R(35, 4)*(g-gc))), gc, 1)

# Cut off the two outer collars at proper distance 4/3.
assert F(7, 5)**2 < 2
assert sum(F(56, 15)**j/factorial(j) for j in range(10)) > 35
assert 8*36**2 < 9*34**2

# Ramps, total variation, and the nodal contributions.
c = R(13, 5)
length = R(8, 3)+(50*R(2, 15)+R(105, 4)+c+R(8, 3)+R(38, 3)*n)/c
margin = R(157, 50)**2*(3*(n+3)*(n+4)-8)-length**2
assert all(a > 0 for a in s.Poly(margin.subs(n, n+2), n).all_coeffs())
print(f"Length checks passed. L <= {length}, B > b_n/10.")
