"""Exact algebra and constant comparisons for EFFECTIVE_TRANSFER.md."""

from fractions import Fraction as Q
from math import factorial

import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions.")


def exp_high(x):
    n = 32
    return sum(x**j / factorial(j) for j in range(n)) + x**n / factorial(n) / (
        1 - x / (n + 1)
    )


def exp_low(x):
    return sum(Q(x) ** j / factorial(j) for j in range(70))


d, G, L, J, V, P, R, H, g, w = s.symbols("d G L J V P R H g w")
m = (1 + d**2) / 3
a, b = 2 * (1 - m), 2 * (1 - 2 * m)
omega = s.Symbol("omega")
omega2 = (25 - 35 * m) / 4
Rt = 2 + 6 * (G - m) / d**2 - R**2 / 2
dVt = H - d * R * V / 2
dHt = (2 * G - 3 * L) * V + d * L * P
dgt = dHt + 2 * d**2 * V * dVt - d**2 * Rt * V - d * R * dVt
expr = dgt - (d * R - d**2 * V) * g + 2 * d * R * g
formula = (2 * G - 4) * V + d * L * P + d**4 * V**3 - d**3 * R * V**2
assert (
    s.cancel(
        (expr - formula)
        .subs(g, H + d**2 * V**2 - d * R * V)
        .subs(H, (2 * G + L - 2) / d**2)
    )
    == 0
)
assert s.cancel(6 * m - 3 * a + 3 * b) == 0
assert s.cancel(a - 2 * b - 2 * d**2) == 0
assert s.cancel(2 * m - 3 * a + 6 - 8 * m) == 0
M = s.Matrix([[2, 1 / d], [-10 * m / d, -3]])
S = s.Matrix([[1, -5 * d / (2 * omega)], [0, 10 * m / omega]])
A = s.Matrix([[-s.Rational(1, 2), omega / d], [-omega / d, -s.Rational(1, 2)]])
for t in M * S - S * A:
    assert s.cancel(s.together(t).as_numer_denom()[0].subs(omega**2, omega2)) == 0
C = s.Matrix([[1, -25 * d / (4 * omega)], [0, -s.Rational(3, 2)]])
assert (S * C - s.diag(1, -s.Rational(3, 2)) * S).applyfunc(s.cancel).is_zero_matrix
print("PASS scaled shell inverse identities and mode conjugacy")

# Inverse on the complex box with old radius 20h.
h = Q(1, 10**8)
D2 = 3 * 20**2 + Q(4, 3) * 80**2 + Q(2, 3) * 100**2
H2 = 20**2 + Q(4, 3) * 80**2
assert 100 * h < 1 and exp_high(Q(1)) < 3
assert (D2 + 1 + 3 * 20 + 3 * 20**2) / 2 < 10000
assert 3 - 2 * 20 * h > 2
assert (2 * 80 + 20**3 * h + 3 * 20**2 + 2 * 20 * 3) / 2 < 1000
assert (Q(4, 3) * 10000 + 3 * 1000 + H2 + 20**2) / 2 < 20000
assert 6 + 20000 * h < 10 and 2000 * h < 1
# Frobenius bounds for S and S^-1, C and its symmetric part.
r2 = Q(1, 2) / Q(15, 8)
assert 1 + Q(25, 4) * r2 + Q(25) / Q(15, 8) < 5**2
assert 1 + Q(9, 32) + 4 * Q(9, 100) < 2**2
assert 1 + Q(9, 4) + Q(625, 16) * r2 < 4**2
assert Q(25, 16) + Q(625, 64) * r2 < (Q("2.4") - Q(1, 4)) ** 2
assert 6 * 50 <= 500 and 1 + 3 * 50 + 3 * 50**2 < 10000
assert 4 * 10**6 + 2 * 5 * (50 + 10 * 50) < 10**7
print("PASS inverse box, mode norms and pointwise estimates")

a0, B, ball = Q(1, 10**25), Q(1, 10**22), Q(1, 10**20)
assert 5 * 2 * ball < h and 10**6 * 2 * ball < 1
assert exp_low(Q(".7")) > 2
assert Q("2.4") * Q("1.4") + 3 * 10**7 * B < Q("3.4")
assert exp_high(Q("3.4")) < 40
assert max(2 * Q(1000, 10**6), 2 * 4 * 10**6 * ball, 80 * 4 * 10**7 * ball) < Q(".01")
assert 40 * 2 * a0 < Q(".99") * ball
assert 8 * a0 / 10**6 + Q(4 * 500 * 2, 10**6 * 3) * B < B
assert 4 * a0 + 6 * 10**6 * B**2 < B
assert 40 * 2 * a0 + 120 * 10**7 * B**2 < B
assert 2 * B < ball and 3 * 10**6 * B / 2 < Q(2, 10**16)
assert 4 * Q("1.4") + 3 * 10**7 * B < 6
assert 6 + Q(22, 7) < 10
print("PASS fixed-point bounds and integrated errors")

# Derivative in the weight exp(t-T). Other rows improve as well.
assert 2 + 2 * 4 * 10**6 * 6 * B * 3 < 3
assert 2 * 4 * 10**6 * 6 * B * 3 < Q(1, 10**13)
assert 40**2 * 2 * 10**7 * 3 < 10**11
assert 40**2 * 2 * 10**7 * 3 * B < Q(1, 10**11)
assert B / exp_low(Q(15, 2)) < a0
assert 6 * a0 < Q(1, 10**24)
assert 2 * a0 + 10**4 * (2 * B) ** 2 < 3 * a0
assert 16 / exp_low(30) + 2 * 10**7 * B + 40 * 10**11 * 3 * a0 < Q(1, 10**9)
assert Q(1, 40**2) - Q(40, 10**11) > Q(1, 2000)
assert 40**2 + Q(40, 10**11) < 2000
assert 40 * 10**11 * 3 * a0 < Q(1, 10**10)
print("PASS variational controls and strict phase derivatives")

# Outgoing affine comparison. z = c*x/d^2.
z = s.Symbol("z")
Ga = m + d**2 * z
Pa = 2 * Ga * (1 - Ga) + d**4 * ((2 + 3 * z) * z - d**2 * z**2 * (1 + z) / Ga)
der = s.diff(Ga**2 * Pa, z) / (Ga**2 * Pa * d**2)
assert s.cancel(der.subs(z, 0) - (2 - m) / (m * (1 - m))) == 0
assert s.cancel((6 * Ga - 2) / d**2 - (2 + 6 * z)) == 0
t = s.Symbol("t")
assert (
    s.cancel(
        t * s.diff(4 * t / (1 - t) ** 2, t) - 4 * t / (1 - t) ** 2 * (1 + t) / (1 - t)
    )
    == 0
)
cut = Q(".001")
assert Q(1, 3) - cut > Q(".33")
assert Q(4, 9) - (4 * cut + cut**2 * 2 + 3 * cut + 4 * cut**2) > Q(".4")
assert 2 + 4 * Q(".51") + 2 + 6 * cut + 4 * (2 * cut + 3 * cut**2) + 10 * cut**2 < 7
assert (2 / Q(".33") + 7 / Q(".4")) * Q("1.01") < 30
assert Q("1.01") ** 2 > 1 + cut
assert Q(".99") ** 2 < 1 - cut
assert 30 / (cut / 2) == 60000
assert 6 - 2 * 60000 * 2 * a0 > 5
assert 8 + 2 * 60000 * 2 * a0 < 9
assert Q("1.9") / 9 > Q(".2") and Q("2.1") / 5 < Q(".43")
assert (2 + 3 * cut) / Q(".99") < 3
assert 3 * 2 / (cut / 2) ** 2 * 2 * a0 < Q(".1")
assert 4 / Q("1.99") ** 2 / (1 - 2 * a0) ** 2 < 2
assert 2 * 30 / 5 < 13
assert Q(3 * 2, 5) < 2
# Residual and weighted comparison.
assert Q(4, 10**6) * (2 + 2 * 500 * 13) < 100
assert 4 * (Q(13, 2) + 2 * 10000 * 13**2 * 2 * a0) < 100
assert 4 * Q(1000, 10**6) * Q(2, 3) < Q(".01")
assert 2 * 4 * 10**6 * ball * Q(2, 3) < Q(".01")
assert 8 * a0 / 10**6 + 4 * 100 * 2 * a0 * Q(2, 3) + Q(".01") * B < B
assert 2 * 100 * 2 * a0 * Q(2, 3) + Q(".01") * B < B
assert 10**6 * B / (a0 * exp_low(50)) < Q(1, 10**10)
assert 4 / exp_low(150) + 10**6 * B < Q(2, 10**16)
print("PASS outgoing affine response and convergence")

# Entry of the core into the data box.
tiny = Q(1, 10**36)
assert 2 + Q(4, 3) * 2 * 4 < 15
assert 15 * tiny + 3 * tiny + tiny**2 < 20 * tiny
assert 6 * 20 * tiny + 5 * tiny + 2 * tiny**2 + tiny**3 + 3 * tiny**2 < 130 * tiny
assert 2 * (20 + 130) * tiny < a0
assert Q(1, 10**30) < a0
print("PASS actual long-core data fit the uniform domain")
