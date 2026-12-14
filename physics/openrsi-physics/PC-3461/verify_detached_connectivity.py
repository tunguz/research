"""Symbolic checks for DETACHED_CONNECTIVITY.md. Requires SymPy."""
from sympy import Matrix, Rational, cancel, diff, exp, symbols

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def check(value):
    assert cancel(value) == 0, value


a, b, R, z, u, q, k, x, G, L = symbols("a b R z u q k x G L")
# Positions -2a and 2b, with slopes a and b, and Q'' = 6G - 2.
length = 2 * (a + b)
check((2 * length - a - b) / (6 * length) - Rational(1, 4))

# At the intrinsic section x = 0, Q = 1, A = Q*(log G)'.
A, C = R / 3 - z, 2 * R / 3
energy = R * (A + C) - A**2 + A * C - C**2
B = 4 - exp(u) + 2 * R**2 / 3 - R * z - z**2
check(energy + 4 - exp(u) - B)

# Columns of every 1-form are its coefficients in dR, dz, du, u=log L.
coords = R, z, u
dr, dz, du = (Matrix.eye(3).col(i) for i in range(3))
dF = Matrix([diff(B, w) / B for w in coords])
dU, dh = 3 * dF + du, -(dF + du) / 2
Ux, hx = R - z, -(R / 3 + z) / 2
flux = 2 * (dr - dz) - (R - Ux / 2) * dU + 6 * hx * dh
alpha = 2 * (dr - dz) - R * dF + z * du
for value in flux - alpha:
    check(value)
curl = Matrix([diff(alpha[(i + 2) % 3], coords[(i + 1) % 3])
               - diff(alpha[(i + 1) % 3], coords[(i + 2) % 3])
               for i in range(3)])
check(alpha.dot(curl) - 8 / B)

# Endpoint variations, A0=delta log p, B0=delta log L, dk=delta k.
A0, B0, dk = symbols("A0 B0 dk")
dU0 = 3 * (A0 - dk / k) + B0
dh0 = -(A0 - dk / k + B0) / 2
check(3 * dk + k * dU0 / 2 - 3 * k * dh0 - k * (3 * A0 + 2 * B0))

# If a C-C pair has the same two inward slopes, both volume and
# angle coordinates give first moments because (Q_v)_v = 6G/L - 2
# for the transformed Q(v)=Q(x)L(x), v=x-z.
def dx(f):
    variables = (x, q, R, L, z)
    values = (1, R, 6 * G - 2, 2 * L * z / q, 1 - L)
    return sum(diff(f, t) * w for t, w in zip(variables, values))


check(dx(x - z) - L)
check(dx(q * L) / L - R - 2 * z)
check(dx(dx(q * L) / L) / L - (6 * G / L - 2))
print("PASS  C-C mean, contact section, endpoint flux and angular moments")
