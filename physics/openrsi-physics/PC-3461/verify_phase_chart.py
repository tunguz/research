"""Rational constants for the global upper chart in PHASE_CHART.md."""

from fractions import Fraction as Q
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def below(a, b):
    assert a < b, (float(a), float(b))
    return b


def exp_lower(x):
    return sum(x**i / factorial(i) for i in range(30))


l = Q(200)
R = Q(".005")
b = Q(10, 3) / l**2
L = Q("6.4")
rootL = Q("2.53")
pi = Q(22, 7)
below(3 * l, exp_lower(L))
below(L, rootL**2)
below(2, exp_lower(Q(".7")))
below(1 + Q(".7") / 6, Q("1.06") ** 2)
below((1 + Q(".7") / 6) / 2, Q(".57"))
below(2 * Q("4.5") * Q("1.06") + 4 / 6, 12)
below(Q("4.5") * Q("1.06") * Q(4, 3) * (1 + Q(1, 12)) / 2, 4)
# S <= 12 L^(3/2)/l for the complementary Jacobi resolvent.
S = below(12 * L * rootL / l, 1)
# Legendre inverse for D-2.
below(
    sum(Q(2 * j + 1, (j * (j + 1) - 2) ** 2) for j in range(2, 6)) + Q(3, 2 * 25),
    Q(".75") ** 2,
)
below(pi**2 / 6, Q("1.3") ** 2)

below(32 / (3 * Q("3.14") ** 2) - 1, Q(".29") ** 2)
print("PASS inverse sums")
# Inputs. Norms are divided by R. Sup norms of F,U,v,j divided by sqrt(l) too.
F = Q("1.2")
U = Q("3.2")
Z = Q("5.5")
fmax = Q(2)
umax = Q("1.5")
v = Q("3.6")
j = Q(4)
g = Q("1.02")
gd = Q(".73")
delta = Q(".003")
kap = Q(".01")
h = below(1 / (1 - delta * R), Q("1.0001"))
al = below((4 + 2 * b) / 3, Q("1.334"))
be = below((2 + 4 * b) / 3, Q(".667"))
vmax = umax + 3 * fmax
jmax = 3 * fmax + 2 * umax + kap
below(Q(10, 3) * jmax * R / (l * 14), Q(".00007"))
er = below(1 / (1 - Q(".00007")), Q("1.0001"))
a = below((er * F + delta) * h, Q("1.21"))
below(Q(2, 3) * (a + g * g * R) ** 2, g * g)
below((a + g * g * R) ** 2 / 3, gd**2)
V = below(Q(35, 6) * a + Q(35, 4) * g * g * R, Q("7.2"))
den = 1 - Q(".05") - V * R * S
tau = below(V * Q("4.5") * (1 + V * R * S / den), 34)
below(tau * rootL * R, l / 10)
below(tau * l * l / (l * l - tau * rootL * R), Q("34.1"))
below(Q("34.1") * rootL / l**2, delta)
tmax = below(1 / (1 - pi * g * R), Q("1.02"))
below((g * tmax) ** 2 / 2, Q(".74") ** 2)
print("PASS phase update and simple eigenvalue")
# Remainders. B is the high U source, J is the F source without U.
N1 = er * (Q(2, 3) * F**2 + al * v**2) / 2
N2 = er * (Q(2, 3) * F * fmax + al * v * vmax) / 2
B1 = below(
    h * (2 * delta * U + er * (2 * F**2 + al * v**2 + be * j**2) / 2) + gd * Z, 21
)
B2 = below(
    h * (2 * delta * U / 14 + er * (2 * F * fmax + al * v * vmax + be * j * jmax) / 2)
    + gd * Z / 14,
    34,
)
U2 = below(Q(".75") * B1, 16)
Us = below(Q(".75") * B2, 26)
Uz = below(2 * U2 + Q("3.5") * B1, 106)
J = below(h * (N2 / 14 + Q("34.1") * rootL / l * Q("1.005") * F) + g * F, Q("3.2"))
# N2, B2 in units sqrt(l)*R^2, J in l*R^2. Resolvent products.
r = below(h * al / (Q(10, 3) - 2 * b), Q(".401"))
F2 = below(r * (U2 + B2 / 28) + J / 2, 9)
Fs = below(
    r * (Us + Q("1.42") * B2 * 15 / l**2 + Q("1.3") * B2 / 14) + Q("1.3") * J, 16
)
Fa = below(r * (2 * B2 / 14 + Q(".51") * B2 / 14) + Q(".51") * J, 5)
cf = below(
    Q(3) / (l * l * 20 * R)
    + (delta / R + (1 + delta * R) * g * g * Q("1.28")) / (1 - b)
    + Q(".29") * F2
    + Q("1.28") * er * b * F * F / 2,
    5,
)
below(1 + (cf + F2) * R, F)
below(Q("1.003") + Fa * R, F)
below(Q("1.42") + Q("1.74") / 14 + (cf / 14 + Fs) * R, fmax)
# Low U coefficients.
e0 = below((10 + 8 * b) / 4, Q("2.501"))
# For complex h, |lambda - 2h| <= lambda - 2 + 2*delta*R <= lambda.
below(delta * R, 1)
below(Q("2.49"), (Q(10, 3) - 2 * (1 + delta * R) * b) / al)
uerr = below(
    Q(".75") * (Q(10, 3) * N2 / (l * 14) + Q(10, 3) / l * g * F * (1 + delta * R)),
    Q(".05"),
)
uall = below(e0 * cf + uerr + U2, 29)
below(e0 + uall * R, U)
below((Q("1.74") * e0 + (2 * (e0 * cf + uerr)) * R) / 14 + Us * R, umax)
below(Q("1.74") * (e0 + uerr * R) + Uz * R, Z)
below(3 + (uall + 3 * (cf + F2)) * R, v)
below(3 + (2 * uall + 3 * (cf + F2)) * R + kap, j)
print("PASS projected fluxes")
# k/b^2 on the complex ball.
eavg = below(cf + Q(".74") * F + tmax * er * b * F * F / 2, 6)
K = below(Q("7.51") * eavg + tmax * er * (3 * F**2 + 2 * v**2 + j**2) / 2, 70)
below(b * K * R, kap)
print("PASS complex bound on angular constant")

# Real second variation. Derivative energy of the projected Jensen test.
below((Q("4.5") * (2 + Q("5.3")) + Q("2.25") + Q(3) / l) / l, Q(".18"))
below(l, exp_lower(Q("5.3")))
below(Q("1.34") ** 2 * 16 / (3 * Q("3.14") ** 2) + 122 / l, 2)
below(1 + cf**2 * R**2, Q("1.001") ** 2)
below(Q("1.42") + (Q("1.74") + cf * R) / 14, Q("1.56"))
A2 = below(
    cf + F2 + Q(10, 3) * Q("1.56") * Q("1.001") / (l * 14 * 2) + delta / R + delta * a,
    15,
)
V2 = below(Q(35, 6) * A2 + Q(35, 4) * g * g, 97)
tau2 = Q("4.5") * rootL * (V2 + V * V * S)
delta2 = below((tau2 + (tau * rootL) ** 2 / l**2) / l**2, Q(".043"))
below(pi * g * (Q("1.003") + 1 / l) * Q("1.001"), Q("3.26"))
below(3 * Q("3.26") / (20 * l), Q(".0025"))
below(Q("1.001") * Q("1.003") * Q("1.42"), Q("1.45"))
q2 = below(
    delta2 / (1 - b) + Q(".0025") + Q("1.45") / l + (1 + Q("1.18") * N1 / l**2 / b) * b,
    Q(".055"),
)
above = below(
    Q("7.51") * q2 - Q("1.5") - Q(".499") ** 2 - Q("1.98") ** 2 / 2, -Q("3.28")
)
small = Q(".000029")
below(16 / (l * l * 14), small)
change = below(Q("13.5") * K * small / (R - 3 * small), Q("5.6"))
below(2 * above + change, -Q(".95"))
print("PASS negative Hessian on radius", small)

# Log slope ratio. T cancels from the difference of linear logarithm terms.
xterr = below(Q(".74") * (1 + tmax), Q("1.5"))
below((1 + Q(".74") * R) * tmax, Q("1.03"))
ierr = below(xterr * F + Q("1.03") * er * b * F**2 / 2, Q("1.81"))
below(Q(1, 3), Q(".578") ** 2)
slopes = below(Q(".578") + (eavg + ierr) * R, Q(".62"))
err = below(2 * ierr + slopes**2 / (1 - slopes * R), Q("4.1"))
rhess = below(2 * err * (R / (R - small)) ** 2, 9)
below(3 * (Q("1.15") + rhess * small) ** 2, 4 * (1 - b) ** 2)
ghess = below(2 * K * (R / (R - small)) ** 2, 143)
grad = below(2 * ghess * small, Q(".009"))
below(100 * grad, Q(".95"))
below(rhess, 8 * Q("1.15"))
print("PASS log slope ratio and normal rotation")

# Explicit two-sided gain at every odd n >= 197.
below(1, Q("3.16") * 100 * Q(comb(200, 100), 4**100) ** 2)
# (13 lambda - 8)/[(lambda - 2)(3 lambda - 8)] >= 4.3/l^2.
below(Q("4.3") * 3 * (1 + 1 / l), 13 - 8 / l**2)
below(
    Q("4.4") ** 2,
    Q("4.3") ** 2 * 8 * (2 / Q("3.16")) ** 3 * (Q("3.14") * 3 / 2) / (3 + 1 / l) ** 2,
)
below(Q("3.31"), Q(10, 3) / (1 + 1 / l))
below(Q("7.49"), Q(25, 10) * (3 - 8 / l**2) / (1 + 4 / l**2))
below(Q("4.55") / (l**2 * 14), Q(".000009"))
below(l * l / (l * l - 6), Q("1.001"))
below(l * l / (4 * l * l - 3), Q(".251"))
du = below(10 + 8 * b, Q("10.001"))
hu = below(
    Q(".401") * du * (Q(5, 8) * Q("1.001") * Q(".251") / 4 + (Q(3, 8) + Q(".18")) / 18),
    Q(".282"),
)
hj = below(Q("1.18") * (N1 / l**2 + g * Q("1.003") / l), Q(".0064"))
mt = below(delta2 / (1 - b) + hu + hj + g / l + b * Q("1.001") ** 2 / 2, Q(".34"))
cv = Q(".000009")
entropy = below(
    15 + (Q("1.5") + (e0 + 3) ** 2 + (3 + 2 * e0 + Q("7.51") * b) ** 2 / 2) * cv**2,
    Q("15.001"),
)
below(entropy + Q("7.51") * mt, Q("17.56"))
below(Q("7.51") * q2 - 15, -Q("14.58"))
aLo = Q("7.49") * Q("4.4")
aHi = Q("7.51") * Q("4.55")
below(70 * small / (R - small), Q(".42"))
below(aHi / (Q("14.58") - Q(".42")), Q("2.42"))
rPeak = below(Q("2.42") / (l * l * 14), small)
below(70 * Q("2.42") / (l * l * 14) / (R - small), Q(".062"))
below((Q(10, 3) * aHi) ** 2 / (4 * (Q("14.58") - Q(".062"))), 225)
below(aHi / (2 * 18), Q("2.42"))
below(165, (Q("3.31") * aLo) ** 2 / (4 * 18))
print("PASS 165 < l^9 log(M_n/K_n) < 225 at odd n >= 197")
