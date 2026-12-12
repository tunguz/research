"""Exact Kerr–AdS5 horizon comparison for PC-3461.

Use Kunduri and Lucietti, arXiv:0806.2051, Appendix C, (207)–(211),
and Gibbons et al., arXiv:hep-th/0404008, (2.2)–(2.7). The parameter
lambda of Gibbons et al. equals -g^2 of Kunduri and Lucietti, or Lambda/4.
The calculation assumes a regular extremal horizon with r = r_+ > 0,
Xi_a, Xi_b > 0. The angular chart uses 0 < z = sin^2(theta) < 1.
"""
from sympy import Function, Matrix, diag, diff, factor, symbols


def check(residual, name):
    value = factor(residual)
    if value != 0:
        raise ArithmeticError(f"{name}: {value}")


r, a, b, lam, z = symbols("r a b lambda z")
R = r**2
A, B = R + a**2, R + b**2
Xa, Xb = 1 + lam*a**2, 1 + lam*b**2
U = A*(1-z) + B*z
f = 1 - lam*R
Delta = f + lam*U
G = R*U/(A*B)

# Angular block in (209) and its independent Kerr–Schild expression
# evaluated at the horizon mass 2M = V. No division by a^2 - b^2.
rotation = Matrix([b*A*z/Xa, a*B*(1-z)/Xb])
H = Delta/U*diag(A**2*z/Xa**2, B**2*(1-z)/Xb**2) + f/(R*U)*rotation*rotation.T
V = f*A*B/R
w = Matrix([a*z/Xa, b*(1-z)/Xb])
Hks = diag(A*z/Xa, B*(1-z)/Xb) + V/U*w*w.T
for i in range(2):
    for j in range(2):
        check(H[i, j] - Hks[i, j], f"angular metric {i},{j}")

# The z Jacobian is essential here. This constant density makes z
# a volume coordinate, up to an affine change of variable.
gzz = U/(4*z*(1-z)*Delta)
volume = A*B/(2*r*Xa*Xb)
check(gzz*(H[0, 0]*H[1, 1] - H[0, 1]**2) - volume**2, "volume squared")
check(diff(G, z, 2), "affine Kerr warp")
print("PASS  both Kerr angular metrics, horizon determinant and affine warp")

# Extremality (207) is V'(r) = 0. At negative lambda it implies
# a^2 b^2 > R^2, so both spins are nonzero.
ext = {lam: (R**2 - a**2*b**2)/(R**2*(A+B))}
check(diff(V, r).subs(ext), "extremal radius")
e = Matrix([2*r*a*Xa/A**2, 2*r*b*Xb/B**2])
omega = Matrix([a*f/A, b*f/B])
for i in range(2):
    check(e[i] + diff(omega[i], r), f"rotation vector {i}")

# h = -d log G + u dphi + v dpsi. The radial part drops out of
# h wedge dh. Orient by dz wedge dphi wedge dpsi.
u, v = (H*e/G).subs(ext).applyfunc(factor)
c1 = 2*a*r*A*B**2/(Xa*R**2*(A+B))
c2 = 2*b*r*B*A**2/(Xb*R**2*(A+B))
check(u - c1.subs(ext)*z*(U+A)/U**2, "h_phi")
check(v - c2.subs(ext)*(1-z)*(U+B)/U**2, "h_psi")
twist = factor((v*diff(u, z) - u*diff(v, z))/volume.subs(ext))
check(twist*G**3 - 16*a*b*r/(A*B*(A+B)), "signed Kerr twist times G^3")
print("PASS  extremality, rotation vector and direct Kerr twist including equal spins")

# For any invariant scalar psi in a constant-volume orbit coordinate,
# W = |dz|^2. The Laplace operator uses the div grad convention.
psi = Function("psi")(z)
W = Function("W")(z)


def diagnostic(p, inverse_radial):
    dp = diff(p, z)
    return diff(inverse_radial*dp**2, z) - diff(inverse_radial*dp, z)*dp


check(diagnostic(psi, W) - W*diff(psi, z)*diff(psi, z, 2), "diagnostic identity")
# The preceding twist identity gives |twist|^(-1/3) = c G with c constant.
check(diagnostic(symbols("c")*G, 1/gzz), "Kerr diagnostic")
print("PASS  intrinsic one-form identity and its vanishing on Kerr–AdS5")
