"""Check algebra and selected numerical margins in POLAR_STABLE.md.

Run with Python 3 and SymPy. This is not an ODE solver or a formal
verification of the analytic comparison argument.
"""

import sympy as s

r = s.Rational
epsilon, eta, amin = r(1, 10**28), r(1, 10**260), r(1, 256)


def zero(expr):
    assert s.cancel(expr) == 0


def positive_coefficients(expr, t):
    """Suffices for positivity on the nonnegative half-line."""
    num, den = map(lambda p: s.Poly(p, t), s.cancel(expr).as_numer_denom())
    assert all(c >= 0 for c in num.all_coeffs() + den.all_coeffs())
    assert num.nth(0) > 0 and den.nth(0) > 0


# Axis variation and affine polynomial
g, v, lam, m, z, t, x = s.symbols("g v lam m z t x")
a = 3 * m - 1
P = v + 2 * g * (1 - g)
F = 2 * g * P * (lam + 2 * (1 - g) * (P - g))
Fg, Fv = s.diff(F, g), s.diff(F, v)
N = Fg - 3 * a * Fv
double = {g: 1 - 2 * m, v: a**2, lam: 0}
zero(F.subs(double) - 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m))
zero(N.subs(double) - 4 * m**2 * (1 - m) * a * (3 - 4 * m))
zero(Fv.subs(double) - 8 * m * (1 - 2 * m) * (2 * m**2 - 2 * m + 1))
for expr, lower in [
    (N, r(1, 5)),
    (6 * N - Fg, r(1, 5)),
    (20 * N - a**2 * s.cancel(Fv / g), 1),
]:
    # On |g|, |v|, |lambda|, |m| <= 1, bound the first derivatives
    # of the numerator by summing absolute polynomial coefficients.
    deriv = sum(
        abs(c)
        for u in (g, v, lam)
        for c in s.Poly(s.diff(expr, u), g, v, lam, m).coeffs()
    )
    assert deriv * eta / amin < r(1, 10**200)
    positive_coefficients(
        (expr.subs(double) / a - lower).subs(m, (2 + 3 * t) / (6 + 6 * t)), t
    )
d = s.Symbol("d")
Q1 = a * (1 - d) * x**2 + a**2 * d * x**3
zero((Q1 / (x * z**2)).subs(x, (1 - z) / a) - (1 - z) * (1 - d * z) / z**2)
Gbar, Qbar = m - a * z, x * z**2
Lbar = 2 - 2 * Gbar + z * (3 * z - 2) * a**2 / Gbar
Lbar -= Qbar.subs(x, (1 - z) / a) * (a**2 / Gbar) ** 2
zero(
    (Lbar - 2 * (1 - m)) / (a * z)
    - 2
    - (3 * z - 2) * a / Gbar
    + z * (1 - z) * (a / Gbar) ** 2
)

# Bounds in the first part of the comparison.
assert r(11, 10) ** 1000 > 1 / epsilon
assert r(11, 10) * (216 * 16 + 180) < 10**5
assert r(11, 10) * 2**8 * (216 * 12 + 90) < 10**6
assert eta * (1 + epsilon**-4 / (2 * amin)) < r(1, 10**12) * amin**2
assert 10**5 * eta * epsilon**-3 < r(1, 10**12) * amin * epsilon**2
assert 6 * 10**5 * eta * epsilon**-3 < r(1, 10**12) * amin * epsilon**3
assert 10**13 * eta * epsilon**-7 < r(1, 10**10) * amin**2 * epsilon
assert 10 * r("1.01") ** 2 / (3 * r(".90") ** 3) < 5
assert 1280**251 < (10**8) ** 100
assert 20**2 * (10**6 / r("5e-9") + 17) + 20 * 10**5 + 33 + 10**10 + 8 * 40 < 10**18

# Conversion of the two scalar modes into the angular vector
Q, G, R, H, Y, W = s.symbols("Q G R H Y W", positive=True)
k = s.Symbol("k", positive=True)
B0 = Q * lam * Y / (2 * k**2 * G)
Bdot = (2 * R - H) * B0 + Q * lam * W * s.sqrt(Q / (2 * k**2)) / (2 * k**2)
C0 = 2 * k * (Bdot + 2 * R * B0)
zero(
    C0
    - 2 * k * (4 * R - H) * B0
    - Q * lam / (2 * k**2 * G) * s.sqrt(20 * G) * s.sqrt(Q * G / 10) * W
)
L, D0, b, p = s.symbols("L D0 b p")
y = ((L + 2) * b + 2 * (L - 1) * k * p) / D0
zero((L + 2) / (L * k**2) * (k * (k * p - b) / 3) + D0 * y / (3 * L * k) - p)
# Bounds in the relative estimate
assert (r("2.01") * r("1.42") / 3 + r("1.43")) < r("2.4")
assert (r("3.01") + r("2.4")) ** 2 + (r("1.3") * r("2.4")) ** 2 < 7**2
margin = (1 + 30 * z) ** 2 * (1 - z) - ((1 + 14 * z) * (1 + r(1, 10**10) * z)) ** 2
positive_coefficients((margin / z).subs(z, t / (2 + 2 * t)), t)
# Elementary rational bounds for e and log(1/epsilon).
lower_e = sum(1 / s.factorial(n) for n in range(12))
upper_e = lower_e + 2 / s.factorial(12)
assert upper_e**15 < 1 + 5 * 10**6
assert lower_e**65 > 1 / epsilon
integrand = (1 + 10**7 * z) * (1 + 2 * z) * (r(1, 2) / z**2 + 2 * 10**6 / z)
co = s.Poly(s.cancel(integrand * z**2), z)
integral_bound = co.nth(0) / epsilon + 65 * co.nth(1) + co.nth(2) / 2 + co.nth(3) / 8
initial = r(1, 2) * 10**18 * epsilon * (1 + 5 * 10**6)
assert initial + epsilon * integral_bound < r("0.51")
assert r("0.5") - 100 * epsilon > r("0.49")
assert r("0.51") < 10 * r("0.49")
A = 10**8 * eta * epsilon**-3
assert 40 * A < epsilon
assert 21 * epsilon < r("5e-7")
assert A**2 < r("0.0005") ** 2 * 8 * epsilon
assert r("6") < 20 * r("0.49")
print("PASS double-end variation and selected margins through the finite cut.")

# Fixed-c direction, plus the mode lower bound in section 6.
K, p0 = s.symbols("K p0")
zero(s.cancel(Fv / g).subs(double) - 8 * m * (2 * m**2 - 2 * m + 1))
f_gap = (8 * m * (2 * m**2 - 2 * m + 1)).subs(m, (2 + 3 * t) / (6 + 6 * t))
positive_coefficients(f_gap - r(6, 5), t)
positive_coefficients(19 - f_gap, t)
volume_gap = s.log(2 * m**3 * (1 - m)) - 2 * s.log((1 - 2 * m) * (1 - m))
positive_coefficients(
    s.diff(volume_gap - 2 * a, m).subs(m, (2 + 3 * t) / (6 + 6 * t)), t
)
mode = K / (2 * g * p0) - 2 * (1 - g) * (p0 - g)
zero(
    g * s.diff(mode, g)
    - 2 * p0 * s.diff(mode, p0)
    - (K / (2 * g * p0) + 2 * g * (p0 - g) + 2 * (1 - g) * (2 * p0 + g))
)
assert 400 + 200 / amin < 10**5
assert (r(1, 10) / 5 - 2 * 10**5 * eta / amin) / 20 > r(1, 10**5)
assert 2 * 10**10 * eta < amin**2 / 100
k_star = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
zero(s.diff(k_star, m) + 8 * m**2 * (1 - m) * (3 - 4 * m) * (3 * m - 1))
zero(F.subs({g: m, v: 0, lam: 0}) - k_star)
for variable in (g, v, lam):
    assert sum(abs(c) for c in s.Poly(s.diff(F, variable), g, v, lam).coeffs()) < 1000
assert (r(8, 9) / 2) * amin / 2 > r(1, 10**4)
qhat = x + (3 * g - 1) * x**2 + v * x**3
zero(1 + s.diff(qhat, x) - 2 * qhat / x - v * x**2)
assert 10 * r("1.2") ** 2 / (3 * r("0.9") ** 3) < 7
assert r("0.22") * 120 > 24
assert amin / 1296 > r(1, 10**8)
X, theta, mu = 10**40, r(1, 10**600), r(1, 10**700)
Gx, Qx = s.symbols("Gx Qx")
energy = Y**2 + Q * (G + mu) * W**2 / 10
energy_rate = (
    s.diff(energy, G) * Gx
    + s.diff(energy, Q) * Qx
    + s.diff(energy, Y) * G * W
    + s.diff(energy, W) * (-10 * Y - 3 * Qx * W) / Q
)
zero(energy_rate + 2 * mu * Y * W - (Gx / (G + mu) - 5 * Qx / Q) * (energy - Y**2))
assert X**2 * 10 * mu < theta
assert r(X, 10**860) < mu
assert r(6 * X, 10**780) < theta
assert 10 * upper_e**7 * 2 / mu * (10**82 / theta) ** 5 < 10**4120
assert 10**2060 * r(1, 10**3000) < r(1, 10**900)
print("PASS fixed-c direction identities and selected initial-mode margins.")
