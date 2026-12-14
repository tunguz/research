"""Exact local identities for SPACETIME_AUDIT.md and finite descent tests."""

from math import gcd
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions.")

# Null strip. Use z=tan(s), v=tan((tau+s)/2) with independent rational derivatives.
z, v = sp.symbols("z v", real=True)
D = (1 + v**2) / 2
r = (z - v) / D
dv = sp.Matrix([D, D])
dr = sp.diff(r, v) * dv + sp.Matrix([0, (1 + z**2) * sp.diff(r, z)])
eta = sp.diag(-1, 1)
g = dv * dr.T + dr * dv.T - r**2 * dv * dv.T
assert (g - (1 + z**2) * eta).applyfunc(sp.cancel).is_zero_matrix
A = sp.Matrix([z, 0])
dchi = sp.Matrix([-v, z - v])
assert (r * dv - A - dchi).applyfunc(sp.cancel).is_zero_matrix
assert sp.cancel(dr[1] * dv[0] - dr[0] * dv[1] - (1 + z**2)) == 0
print("PASS null strip metric, gauge and area")

# Global frame, curvature and lift law.
t, s, u, w = sp.symbols("t s u w", real=True)
Z = sp.Matrix([sp.cos(t) / sp.cos(s), sp.sin(t) / sp.cos(s), sp.tan(s)])
L = sp.diag(-1, -1, 1)
assert sp.trigsimp(Z.dot(L * Z)) == -1
basis = sp.cos(s) * Z.jacobian([t, s])
assert (basis.T * L * basis - eta).applyfunc(sp.trigsimp).is_zero_matrix
J = sp.Matrix([[0, 1], [1, 0]])
for coord, coeff in ((t, sp.tan(s)), (s, 0)):
    assert (
        (eta * basis.T * L * basis.diff(coord) - coeff * J)
        .applyfunc(sp.trigsimp)
        .is_zero_matrix
    )


def boost(x):
    return sp.Matrix([[sp.cosh(x), sp.sinh(x)], [sp.sinh(x), sp.cosh(x)]])


assert (boost(u).diff(u) - J * boost(u)).is_zero_matrix
for sign in (-1, 1):
    E = sp.diag(1, sign)
    assert E * J * E == sign * J
    assert (
        (boost(u) * E * boost(w) * E - boost(u + sign * w))
        .applyfunc(sp.trigsimp)
        .is_zero_matrix
    )
print("PASS hyperboloid frame connection and rapidity composition")

# Linear base transport in columns Z, U, JU. Gram matrix is conserved even at c=0.
c, p = sp.symbols("c p", real=True)
mat = sp.Matrix([[0, c, 0], [1, 0, p], [0, p, 0]])
gram = sp.diag(-1, c, -c)
assert (mat.T * gram + gram * mat).is_zero_matrix
assert J**2 == sp.eye(2) and J.T * eta + eta * J == sp.zeros(2)
print("PASS charged base transport identities")

# The unique subgroup of the target deck group of order m.
# Check signed reversal, inversion and the homogeneous eigenspace rule.
for n in range(1, 129):
    for q2 in range(n):
        if gcd(q2, n) != 1:
            continue
        for m in range(1, n + 1):
            if n % m:
                continue
            step = n // m
            allowed = {(j * step, j * q2 * step % n) for j in range(m)}
            assert len(allowed) == m
            complex_basis = {(x, -y % n) for x, y in allowed}
            for q1 in range(m):
                if gcd(q1, m) != 1:
                    continue
                a, b = step % n, q1 * step % n
                for d in (-1, 1):
                    assert ((d * a % n, d * b % n) in allowed) == ((q1 - q2) % m == 0)
                    assert ((-d * b % n, -d * a % n) in allowed) == (
                        (q1 * q2 - 1) % m == 0
                    )
                assert ((a, -b % n) in complex_basis) == ((q1 - q2) % m == 0)
                assert ((a + b) % n == 0) == ((1 + q1) % m == 0)
print("PASS deck inclusions, signs and repeated eigenvalues through order 128")
