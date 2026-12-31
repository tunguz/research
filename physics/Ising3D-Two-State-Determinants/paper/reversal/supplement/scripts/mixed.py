from sympy import Poly, cancel, diff, expand, factor, prod, symbols

s, M, B, D, E, q, l, p, k, v, Y = symbols("s M B D E q l p k v Y")


def assert_zero(expr):
    assert cancel(expr) == 0, factor(expr)


# trace coordinates directly
u, d, e, b, i, g = (
    s * M,
    s * (M + p),
    s**2 * E,
    s * B,
    s * (l / 2 + s * M * B),
    s * (q + s * M * B),
)
a, c = 1 + u, u - 1
h = (u**2 - 1) / 2 + u - d
f = c * c / 2
beta = cancel(d + f - a * c + h)
alpha = a - c
assert_zero(beta - 1)
theta = g - i
delta = d + e - a * b + g
xi = beta + d - f - alpha * b + theta
w = 1 + s / Y - v
X = Y / s
Z = X * w
F0 = 1 + (a * a - 2 * d - 2 * theta) * X + beta * (4 * delta - 2 * xi + beta) * X**2
F1 = b - a - (beta * (a - b) + alpha * (2 * delta - xi)) * X
H0 = 1 + (a * a - 2 * d) * X + beta * (2 * d + 2 * f - beta + 8 * e) * X**2
H1 = -a - (beta * c + alpha * (d + f + 4 * e)) * X
F = cancel((F0 + F1 * Z + delta * Z * Z) / (v * X))
H = cancel((H0 + H1 * Z + (d + 2 * e) * Z * Z) / (v * X))
L = 1 - M * Y * w + s * M * M * Y
assert_zero(
    F - L - B * Y * w - (l - 2 * p - 2 * q) * Y - (p + q + s * E) * Y * (w - 2) ** 2 / v
)
assert_zero(H - L + 2 * p * Y - (p + 2 * s * E) * Y * (w - 2) ** 2 / v)
T = (1 - s / Y) ** 2
branch_q = [-2, 1]
for j in range(2):
    subs = {
        M: 1,
        p: (k - 1) * (1 - k * s),
        E: k * (k - 1) / 2,
        q: (k - 1) * (branch_q[j] + k * s) / 2,
        B: [(2 - 3 * k) / 2, (3 * k - 1) / 2][j],
    }
    HH = expand(H.subs(subs))
    FF = expand(F.subs(subs))
    h0 = HH.coeff(v, 0)
    f0 = FF.coeff(v, 0)
    assert_zero(HH - h0 - k * Y * v - (k - 1) * Y * T / v)
    assert_zero(FF - f0 - [3 * k * Y * v / 2, 3 * (k - 1) * Y * T / 2 / v][j])
    base = {k: 1, s: 0, l: 0}
    assert_zero((3 * h0 - 2 * f0 if j == 0 else f0**2).subs(base) - 1)
print("Mixed tensor and both single-axis branch formulas verified")
# J2 quadratic numerator and J3 from derivatives in p
V = symbols("V0:3")


def tensor(H, F, E):
    hs = [H.subs(v, x) for x in V]
    fs = [F.subs(v, x) for x in V]
    return prod(fs) + sum(
        (hs[i] - fs[i]) * fs[i - 1] * fs[i - 2]
        - E * Y**2 * (V[i] - V[i - 1]) ** 2 / (V[i] * V[i - 1]) * fs[i - 2]
        for i in range(3)
    )


P, Q, t = symbols("P Q t")
base = {s: 0, p: P * t, q: Q * t, E: t, l: 0}
R = tensor(H.subs(base), F.subs(base), t).subs(V[2], 1)


def table(f):
    return Poly(expand(f * prod(V[:2])), *V[:2], t)


R = table(R)
R0 = R.coeff_monomial((1, 1, 0))
R1 = R.coeff_monomial((0, 1, 1))
R2 = R.coeff_monomial((0, 0, 2))
N = B * Y * P - (1 - M * Y) * Q - Y * (1 - (M - B) * Y)
assert_zero((R2 * R0 - R1**2) + Y**2 * N**2)
assert_zero(R0 - (1 - (M - B) * Y) * (1 - (M + B) * Y))
D1 = cancel(
    diff(
        (-(Y**2) * (N / (1 - (M - B) * Y)) ** 2).subs({M: 1, Y: (1 - t) / (1 + B)}), t
    ).subs(t, 0)
)
assert_zero(D1.subs({P: 2, Q: 2 * B / (1 + B)}))
assert_zero(4 * diff(D1, Q).subs({P: 2, Q: 1, B: 1}) + 1)
print("J2 quadratic and implicit equation verified")
R = tensor(H.subs(base), F.subs(base), t).subs({P: 1, Q: -1})
r = Poly(expand(R * prod(V)), *V, t)
assert r.degree(t) == 1
R0 = r.coeff_monomial((1, 1, 1, 0))
R1 = r.coeff_monomial((0, 1, 1, 1))
K = 1 - (M + 2 * B) * Y
assert_zero(R0 - (1 - (M - B) * Y) ** 2 * K)
assert_zero(R1 - Y * (1 - (M - B) * Y) ** 2)
J3 = cancel(-2 * (R1 / R0) ** 3)
assert_zero(-4 * Y * diff(J3, Y) / 3 - 8 * Y**3 / K**4)
print("J3 derivative after exact division and residue choice verified")
# J1 explicit coefficient of s at linear order in E
w2, w3 = symbols("w2 w3")
R = tensor(
    H.subs({M: 1, p: 2 * t, E: t, q: Q * t, l: 0}),
    F.subs({M: 1, p: 2 * t, E: t, q: Q * t, l: 0}),
    t * T,
)
R = R.subs({V[1]: 1 + s / Y - w2, V[2]: 1 + s / Y - w3})
C = cancel(R.subs(t, 0)).subs(V[0], 0)
A = cancel((R * V[0]).diff(t).subs(t, 0)).subs(V[0], 0)
f = -A / C / (1 - s / Y)
base0 = {w2: 0, w3: 0, s: 0}
L2r = cancel(
    sum(diff(f, x, 2).subs(base0) for x in (w2, w3)) / Y + diff(f, s).subs(base0)
)
principal = cancel(L2r * (Y - 1) ** 2).subs(Y, 1)
assert_zero(
    principal.subs(Q, 2 * B / (1 + B)) + 4 * B**3 * (B - 1) * (2 * B + 1) / (1 + B)
)
print("L2/s initial form verified directly")
# Both factorizations as polynomial identities, with the constant terms of H,F left arbitrary
h0, f0, T0 = symbols("h0 f0 T0")
S = sum(V)
S2 = sum(V[j] * V[j - 1] for j in range(3))
N = sum(1 / x for x in V)
N2 = sum(1 / (V[j] * V[j - 1]) for j in range(3))
for j in range(2):
    HH = h0 + k * Y * v + (k - 1) * Y * T0 / v
    FF = f0 + [3 * k * Y * v / 2, 3 * (k - 1) * Y * T0 / 2 / v][j]
    lhs = tensor(HH, FF, k * (k - 1) * T0 / 2)
    if j:
        rhs = (3 * h0 - 2 * f0 + k * Y * S) * (
            f0**2 + (k - 1) * Y * T0 * f0 * N + 3 * (k - 1) ** 2 * Y**2 * T0**2 * N2 / 4
        )
    else:
        rhs = (f0**2 + k * Y * f0 * S + 3 * k**2 * Y**2 * S2 / 4) * (
            3 * h0 - 2 * f0 + (k - 1) * Y * T0 * N
        )
    assert_zero(lhs - rhs)
print("Both branch factorizations verified")
x = symbols("x")
F = (x**2 - 1) ** 3 * x**2 * (x - 1) - (x**2 + 1) ** 5
G = 1 - x - x**3 - x**9
identity = (x**7 + x**6 + x**4 + x**2 + 1) * F + (
    -(x**8) + x**6 - x**5 + x**3 + x**2 - x - 1
) * G
assert Poly(identity - 1, x, modulus=3).is_zero
print("Bezout certificate verified")
