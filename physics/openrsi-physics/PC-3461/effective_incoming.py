"""Algebra and scalar margins for EFFECTIVE_INCOMING.md."""

from fractions import Fraction as Q

import sympy as s

if not __debug__:
    raise RuntimeError("Use assertions.")


def homogeneous(v):
    g = (1 + v) / 3
    return 8 * g**3 * (1 - g) ** 2 * (1 - 2 * g)


def jet(g, slope, curvature):
    p = 2 * g * (1 - g) + slope
    return 2 * g * p * (curvature + 2 * (1 - g) * (p - g))


chi, b, d, lam, x = s.symbols("chi b d lambda X")
m = (1 + chi) / 3
g = m + chi * b
k = homogeneous(chi)
J = s.cancel((jet(g, chi**2 * d, chi**3 * lam) - k) / chi**2)
origin = {b: 0, d: 0, lam: 0}
assert J.subs(origin) == 0
assert sum(map(abs, J.as_poly().coeffs())) == Q(2326, 9)
assert s.Poly(J, b, d, lam).total_degree() == 6
jb = J.diff(b).subs(origin)
jd = J.diff(d).subs(origin)
assert s.expand(jb + 8 * (chi - 2) * (1 + chi) ** 2 * (4 * chi - 5) / 81) == 0
assert s.expand(jb + 2 * jd) == 0
assert 8 * Q("1.5") * 3 / 81 > Q(".4")
assert Q(2326, 9) / Q(".4") < 1000
print("PASS incoming polynomial and fixed-K axis tangent")

F = b + d * x
G = m + chi * F
L = x * (1 + (1 + 3 * b) * x + d * x**2)
p = 2 * G * (1 - G) + chi**2 * (L.diff(x) * d - chi * L * d**2 / G)
bracket = 2 * d / G + p.diff(x) / (chi * p)
assert s.expand(L.diff(x, 2) - 2 - 6 * F) == 0
assert s.expand((L.diff(x) ** 2 - 4 * L).subs(origin)) == 1
assert bracket.subs(origin) == bracket.diff(b).subs(origin) == 0
assert s.cancel(bracket.diff(d).subs(origin) - 2 / m - 1 / (1 - m)) == 0
M0 = 10**220
xi = 10**16
assert (1000 * xi * (1 + xi)) ** 5 < M0
assert (xi * (1 + xi)) ** 4 < M0
assert 10**6 * xi**4 * 100 < M0
assert Q(1, 4 * xi * (1 + xi)) < Q("1e-32")
assert (2400 + 7 + 4) / Q("1.3") < 3000
assert -2993 + 2001 < -40
assert 16 + 1 < 20 and 20 - 1000 < -42
assert 6 - 50 < -42 and 6 - 40 < -33
print("PASS homogeneous cut derivative, energy and phase margins")

D, B, G, L, eps, Gp, Lp = s.symbols("D B G L eps Gp Lp")
a = (G + eps) * L / (10 * chi)
E = D**2 + a * B**2
Ep = (
    E.diff(D) * G * B / chi
    + E.diff(B) * (-10 * D / L - 3 * Lp * B / L)
    + E.diff(G) * Gp
    + E.diff(L) * Lp
)
assert (
    s.cancel(Ep - (Gp / (G + eps) - 5 * Lp / L) * a * B**2 + 2 * eps * D * B / chi) == 0
)
# Exponents are powers of M. Use 1/chi < M^(1/5).
horizon, floor, error, regulator, jet_size = 3100, -6000, -21000, -14000, -60000
assert error + 2 * horizon - regulator < -1
assert error + 4 * horizon - floor < -1
assert 2 * horizon + regulator + Q(1, 5) - floor < -1
assert 2 * horizon + Q(1, 5) < 6201
assert 6201 - floor + 1 <= 12202
assert 14001 + 5 * 12202 + 1 <= 76000
assert 2 * jet_size + 76000 + 1 < 2 * error
assert -horizon + Q(1, 5) < -3098
assert -3098 + 2 * 1400 < -1
assert Q(floor, 2) + Q(1, 10) < -2998
print("PASS regularized energy identity, integrated error and continuation margins")

v, u, alpha = s.symbols("v u alpha")
assert s.expand(jet((1 - 2 * v) / 3, v**2, 0) - homogeneous(v)) == 0
assert s.expand(jet((1 + v) / 3, 0, 0) - homogeneous(v)) == 0
assert (
    s.expand(
        -homogeneous(v).diff(v) - 8 * v * (2 - v) * (1 + v) ** 2 * (5 - 4 * v) / 243
    )
    == 0
)
assert 8 * Q("1.4") * Q("2.6") / 243 > Q(".1")
f1 = 1 + alpha * u + d * u**2
f2 = 1 + 2 * alpha * u + 3 * d * u**2
assert s.expand(3 * f1 - f2 - alpha * u - 2) == 0
assert s.expand(f2 - 2 * f1 - d * u**2 + 1) == 0
assert Q(8, 15) * (1 - 2 * Q(8, 15)) < -Q(".03")
assert Q(".9") * (1 - 2 * Q(".9")) < -Q(".7")
assert 2 * 1003 < 10**6
print("PASS both affine limits, homogeneous derivative and near-G=1 exception")

assert -2988 + 2 * 1250 < -90
# log M > 220 log 10, used to bound the retained negative side
assert (1250 * 220 - 100) * Q(".99") > 1200 * 220
assert 202 * Q("1e-76") * 2 < Q("1e-72")
assert Q("1.44") - Q(6 * 10**13 + 8, 10**15) - Q(1, 500000) > 1
assert Q("1.44") * 50000 - 1 > 60000
assert 3 * Q("1.44") - Q(60002, 50000) > Q("3.1")
print("PASS long negative side, forced crossing and final exponential separation")

assert Q(1003, 100) * Q("1e-10") + Q("1e-4") < Q(".001")
assert 1300 + Q("1.5") * (122 * 10**11 + 1) + 3 * 123 * 10**11 + 1 < 6 * 10**13
assert Q("1.72") - Q(16 * 10**13 + 902, 10**15) - Q(3001, 50000) > Q("1.44")
assert Q(10, 24) * Q("1e-6") * 10**10 > 1
print("PASS near-G=1 bootstrap, preserved gain and small-jet cancellation")
