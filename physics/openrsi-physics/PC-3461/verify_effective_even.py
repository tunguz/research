"""Exact constants and algebra in EFFECTIVE_EVEN.md. Run with SymPy.

This checks the arithmetic and polynomial steps. The analytic estimates,
operator arguments and use of the earlier length certificates are in the note.
"""

from fractions import Fraction as F
from math import factorial
import sympy as s

if not __debug__:
    raise RuntimeError("Run without -O to check all inequalities.")


def zero(poly):
    assert s.simplify(poly) == 0, poly


def positive(poly, var):
    # Positive polynomial on the nonnegative half-line.
    p = s.Poly(s.expand(poly), var)
    assert p.eval(0) > 0 and all(c >= 0 for c in p.all_coeffs()), p


def exp_lower(x):
    return sum(x**i / factorial(i) for i in range(25))


def hom(m):
    return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


# l >= N. L_* = log(3l) < L at N. All ratios L_*^a/l^b used below
# to check uniform error bounds are decreasing on this half-line.
N, L = F(200), F("6.4")
assert exp_lower(L) > 3 * N and exp_lower(F("5.3")) > N
pi0, pi1 = F("3.14159"), F(22, 7)
b = F(10, 3) / N**2
m = (1 - b) / 3
H = F("0.982")  # lower bound on H/b
assert hom(m) > F("0.043895589")
assert 1 / m < F("3.01") and 2 * (1 - m) < F("1.334")
assert H * F(10, 3) * (F("0.54915") * (1 - 2 / N) + F("5.642") / (pi0 * N)) ** 2 < 1
assert exp_lower(F(12)) > 1 + 4 / b and b**2 * 12 < F("0.0003") ** 2
sig = F("0.155")
assert (1 - b) * (F("0.76") * sig**2 - F("1.73") * F("0.0003") * sig) > 1 - H
eta = F("2.5")
assert F("3.01") * eta < F("2.75") ** 2
assert eta < F("1.6") ** 2
assert F(1, 12) + F("2.75") * b * sig / 4 < F("0.084")
assert 4 * eta * F("0.084") < F("0.92") ** 2
q = F("1.08") * sig
assert 1 - q > F("0.83")
assert 3 * (1 - m) * eta < F("5.03")
assert 3 * F("1.6") + F("3.75") * b * sig + F("2.75") < 8
assert 2 * 8 + 6 * sig < 17
assert 17 * pi1 / (2 * F("0.83")) < 33
assert F("1.334") * (2 * F("3.75") + F("3.01") * eta / 2) < F("15.1")
assert F("15.1") / F("0.83") < F("4.3") ** 2

# First-order terms of both fluxes after subtraction of the seed.
u, f, x, B, J, p = s.symbols("u f x B J p")
M = (1 - B) / 3
a, c = 2 * (1 - M), 2 * (1 - 2 * M)
zero(2 * M * f + a * (u - 3 * f) + (s.Rational(10, 3) + 8 * B / 3) * f - a * u)
zero(6 * M * f + a * (u - 3 * f) + c * (3 * f - 2 * u) + 2 * B * u)
d = 1 - x * x
zero(-s.diff(d * s.diff(s.sqrt(d), x), x) - 2 * s.sqrt(d) + 1 / s.sqrt(d))

# h coefficients. a_{i+1}/a_i = (2i+1)/(2i+2).
i = s.symbols("i")
assert s.expand((3 * i + 1) * (2 * i + 2) ** 2 - (3 * i + 4) * (2 * i + 1) ** 2) == i
j = i + 2
positive(3 * (3 * j / 2 + 1) * (j - 1) * (j + 2) - 2 * (2 * j + 1) * j**2, i)
assert 3**2 * F(3, 2) < F("3.7") ** 2
assert F("4.5") * (2 + F("5.3")) + F("2.25") < N * F("0.18")
assert 3 * F("3.7") * L + 1 < 16 * L
assert F("0.18") < F(3, 4) * (4 / pi1 - 1)
assert (1 - F(1, 4) * (1 + 1 / (N + 1))) * F("1.34") > 1
assert F("1.34") ** 2 * 16 / (3 * pi0**2) < 1
assert F("0.51") * 9 * 8 * pi1**2 / 3 < 122
assert 1 + 122 / N + (16 * L) ** 2 * F("1.6") * b * sig < F("2.1")
assert F("2.5") + F("0.3") * F("10.06") < 6
assert (F("0.3") * F("1.08")) ** 2 * F("2.1") * F("15.1") / F("0.83") < F("2.1") ** 2
assert (1 - b) * (1 - 6 * b - F("2.1") * F("1.83") / N) > F("0.98")
assert F("1.83") ** 2 > F(10, 3)
print("PASS mean and flux constants, Legendre inversion and quadratic length gap")

# Bounds in phase coordinates.
sig = F("0.136")
assert F("0.98") * sig**2 > 1 - H
q = F("1.06") * sig
lo, hi = F("0.85"), F("1.17")
assert 1 - q > lo and (1 + q) / H < hi
assert 2 * F("1.06") / H < F("2.16")
assert 1 / (1 - q) < F("1.1") ** 2
assert 33 * F("1.1") < 37 and F("4.3") * F("1.1") < 5
assert (F("3.3") * H) ** 2 * lo > F("2.75") ** 2 + F("1.06") ** 2
assert (hi / lo * F("3.3")) ** 2 * F(4, 3) < F("5.3") ** 2
assert 35 * F("3.3") / 6 == F("19.25")
# Two contractions. Substitute the two integration by parts identities.
y, z, a0 = s.symbols("y z a0")


def contraction(linear):
    hz = 0 if linear else y**2
    t = (a0 / 6) ** 2 - (-a0 / 6 + z / 2 + hz / 4) ** 2
    s0 = s.expand(t).subs(a0 * z, 2 * z**2 + y**2 / 2 + z * hz)
    if not linear:
        s0 = s0.subs(a0 * y**2, s.Rational(5, 3) * z * y**2 + y**4)
    zero(s0 - (y**2 + z**2) / 12 - z * hz / 18 - hz**2 / 48)


contraction(False)
contraction(True)
assert F(1, 18) ** 2 < F(4, 12 * 48)
# 2 integral sin^3 <= (4/3) sin^4, with x=cos(theta) in [0,1].
zero(
    s.Rational(4, 3) * (1 - x**2) ** 2
    - 2 * (s.Rational(2, 3) - x + x**3 / 3)
    - s.Rational(2, 3) * x * (1 - x) ** 2 * (2 * x + 3)
)
zero((x + i + 1) ** 2 - (2 * x + 1) * (2 * i + 1) - (x - i) ** 2)

# y_j at center by direct orthogonality and differentiation for test degrees.
for j in range(18):
    l = j + 3
    r = l + s.Rational(1, 2)
    P = s.diff(s.legendre(l, x), x, 3)
    C2 = r * factorial(j) / factorial(j + 6)
    zero(C2 * s.integrate(d**3 * P**2, (x, -1, 1)) - 1)
    h = j // 2
    ah = lambda k: s.binomial(2 * k, k) / 4**k
    if j % 2 == 0:
        zero(C2 * P.subs(x, 0) ** 2 - r * ah(h) * ah(h + 3))
        zero(s.diff(P, x).subs(x, 0))
    else:
        zero(
            C2 * s.diff(P, x).subs(x, 0) ** 2
            - r * (2 * h + 1) * (2 * h + 7) * ah(h) * ah(h + 3)
        )
        zero(P.subs(x, 0))
for parity in (0, 1):
    r = 2 * i + s.Rational(7, 2) + parity
    w = r**2 - s.Rational(35, 4) if parity == 0 else (2 * i + 1) * (2 * i + 7)
    positive(s.Rational(49, 100) * r**2 * (3 * i + 1) * (3 * i + 10) - w**2, i)
assert F(315, 32) * F(27, 256) < F("1.5") ** 2
t0 = F("0.75") - F("0.89") / F("5.5")
assert (t0 - t0**3 / 6) ** 2 * F("5.5") ** 2 > F(35, 4)
assert 1 - F("0.75") ** 2 / 2 > F("0.71")
assert F("0.89") ** 2 + 2 * F("0.89") ** 3 / (3 * F("2.9")) < 1
assert F("2.9") ** 2 < F(35, 4) < 9
assert F("0.89") * F("0.71") > F("0.63")
assert 1 - 3**2 / (3 + F("0.63")) ** 2 > F("0.316")
assert F("0.7") / F("0.316") < F("1.5") ** 2
assert (1 + 1 / (2 * N)) ** 2 * pi1 / 4 < F("0.8")
assert F("1.5") * (1 + 1 / (2 * N)) * pi1 < 5
# log(3/2) >= 1/2 - 1/8 by integrating 1/(1+x) >= 1-x.
assert F("0.8") < F("2.25") * F(3, 8)
print("PASS phase coordinate, Riccati contraction and Jacobi basis bounds")

# Two Legendre inverses and the upper perturbation matrix.
assert F("4.5") * F("19.25") < 87
assert F("4.5") * 35 / 6 < 27 and F("4.5") * 35 / 12 + 27 < 41
assert 5 * 35 * F(2, 3) < 117
assert 35 * (F(1, 6) + F(1, 4)) < 15
assert 1 + F("2.16") * F("2.75") / lo < 8
assert 15 * 8 / H < 125 and 15 / H < 16 and F("5.3") ** 2 * 41 < 1152
assert pi1**2 / 6 < F("1.3") ** 2
assert 5 / F("3.9") ** 2 + F(1, 6) < 1
assert (1 + F("1.3") / 14) / (1 - F("2.1") / N**2) < F("1.1")
assert 2 / H < F("2.1")
assert F("5.3") * 37 < 197
assert F("1.1") * (F("7.1") / H + 197) < 225
assert 6 / lo < F("7.1")
assert eta / lo < 3 and F("5.03") / lo < 6
assert F("1.6") ** 2 < F("1.74") ** 2 * lo
assert F("15.1") / lo / H < 19
assert F(1, 4) + F("1.3") ** 2 * F("1.6") * b * N * sig / lo < F("0.52") ** 2
assert (F("5.3") * F("0.52")) ** 2 * 19 < F("12.1") ** 2
assert 118 * 3 * F(10, 3) / H < 1250
assert (
    225 * F("1.334") / (3 * H**2) + F("7.8") / (H**2 * 14) + F("12.1") / (H * F("1.73"))
) < 115
assert F("1.73") ** 2 < 3
assert F("1.74") * (1 + 1 / N) / (2 * H**2) < 1
assert 2 * (1 + 2 / (F("0.98") * sig**2)) < exp_lower(F("5.5"))
sqrtL = F("2.53")
assert sqrtL**2 > L
assert 87 * sqrtL * sig * F("5.5") / (2 * N) < F(1, 2)
Pstar = 27 * sqrtL
close = (16 + sig * N * Pstar) / N**2 + (
    125 + 1152 * sqrtL + 1250 / N + 115 * Pstar + 2 * 87**2 * L**2 / N
) / (F("0.98") * N**2)
assert close < 1
print(f"PASS final Rayleigh inequality, ratio <= {float(close):.6f} rounded")
