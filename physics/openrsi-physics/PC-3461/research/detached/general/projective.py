"""Check differential identities in projective.md and support.md. Run with SymPy."""

from sympy import (
    Function,
    Rational,
    cosh,
    diff,
    exp,
    integrate,
    simplify,
    sinh,
    sqrt,
    symbols,
)

if not __debug__:
    raise RuntimeError("Enable assertions.")

x, z, eps, k, c, tau, g, p, length = symbols(
    "x z eps k c tau g p length", positive=True
)
Q = Function("Q")(x)
R = diff(Q, x)
G = (diff(Q, x, 2) + 2) / 6
a = Q ** Rational(1, 4)
V = (16 * G - 2) / Q - 2 * (R / Q) ** 2
assert simplify(V - 10 / (3 * Q) - 32 * diff(a, x, 2) / (3 * a)) == 0
f = Function("f")(x)
af = a * f
V2 = 10 / (3 * af**4) + 32 * diff(af, x, 2) / (3 * af)
assert (
    simplify(
        diff(a**2 * f.diff(x), x)
        - 3 * (V2 - V) * a**2 * f / 32
        - 5 * (f - f ** (-3)) / (16 * a**2)
    )
    == 0
)
print("PASS volume oscillator and coercive difference identity")


def ds(y):
    return sqrt(Q) * diff(y, x)


S = ds(ds(ds(x))) / ds(x) - 3 * (ds(ds(x)) / ds(x)) ** 2 / 2
B = simplify(ds(ds(S)) + 4 * S**2)
assert (
    simplify(
        10 / Rational(3)
        + 35 * S / 6
        - (35 * G / 2 - Rational(5, 2) - 35 * R**2 / (16 * Q))
    )
    == 0
)
assert (
    simplify(4 * B - diff(Q, x, 2) ** 2 + 2 * R * diff(Q, x, 3) - 2 * Q * diff(Q, x, 4))
    == 0
)
assert simplify(ds(B) - 3 * Q ** Rational(3, 2) * diff(G, x, 3)) == 0
assert (
    simplify((3 * g - 1) ** 2 - 3 * (p - 2 * g * (1 - g)) - (1 + 3 * g * g - 3 * p))
    == 0
)
indicial = lambda b: b * (b - 1) - Rational(35, 4)
assert indicial(Rational(7, 2)) == 0 and indicial(Rational(11, 2)) == 16
T = c * x / (1 + (c - 1) * x)
b = diff(T, x, 2) / diff(T, x)
assert simplify(diff(b, x) - b**2 / 2) == 0
DT = lambda y: diff(y, x) / diff(T, x)
assert simplify((DT(DT(diff(T, x) ** 2 * Q)) + 2) / 6 - G - (b * R + b**2 * Q) / 2) == 0
print("PASS Schwarzian, cap values, mode coefficients and projective transformation")

d = Function("d")(x)
Qe = Q * exp(eps * d)
Ve = (16 * (diff(Qe, x, 2) + 2) / 6 - 2) / Qe - 2 * (diff(Qe, x) / Qe) ** 2
assert simplify(3 * Q * diff(Ve, eps).subs(eps, 0) - 2 * (4 * ds(ds(d)) - 5 * d)) == 0
Y = k**2 * c * z**2
dY = -2 * k**2 * tau / (sqrt(3) * z)
assert simplify(-diff(Y, z) * dY + Y * diff(dY, z) - 2 * sqrt(3) * k**4 * c * tau) == 0
A, L, C = symbols("A L C")
iL, iJ = (4 * L + A - C) / 3, (2 * L + 2 * A + C) / 3
n1, n2, n3 = iJ - 2 * A, iL - iJ, iJ
assert (
    simplify(n3 - n1 - 2 * A)
    == simplify(n2 + 2 * n3 - 2 * L - A)
    == simplify(n1 - 2 * n2 + n3 - 2 * C)
    == 0
)
# Integration by parts with arbitrary Neumann data at a fixed proper length.
s, total = symbols("s total", positive=True)
alpha = sqrt(5) / 2
rho = Function("rho")(s)
for a, endpoint in ((s, A / k - L / length), (total - s, -L / length)):
    weight = cosh(alpha * a)
    flux = (weight * rho.diff(s) - weight.diff(s) * rho) * 8 / 3
    assert simplify(3 * flux.diff(s) - weight * (8 * rho.diff(s, 2) - 10 * rho)) == 0
    primitive = flux.subs(rho.diff(s), 0)
    jump = primitive.subs(s, total).subs(
        rho.subs(s, total), A / k - L / length
    ) - primitive.subs(s, 0).subs(rho.subs(s, 0), -L / length)
    assert simplify(jump + 8 * alpha * sinh(alpha * total) * endpoint / 3) == 0
# The fixed-volume derivative and its two moments, with arbitrary H.
y = symbols("y", positive=True)
H = Function("H")(y)
hx = 6 * integrate((x - y) * H, (y, 0, x))
assert simplify(hx.diff(x, 2) - 6 * H.subs(y, x)) == 0
assert simplify(hx.diff(x).subs(x, length) - 6 * integrate(H, (y, 0, length))) == 0
print("PASS normalized variation, opposite residue and jet normal identities")
