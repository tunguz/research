"""Direct extremal Kerr–de Sitter comparison for the affine PC-3461 family.

Gibbons, Lü, Page and Pope, hep-th/0404008, (2.2)–(2.7), in dimension five.
Here lambda = Lambda/4. Use positive horizon radius r, squared radius R,
signed rotations a,b and z = sin²(theta). The symbols y and rho denote the
ambient radius squared and the scaled near-horizon radius, respectively.
No formula divides by either spin, their difference or the signed c.
"""
from sympy import Matrix, diag, diff, factor, symbols


def check(name, residual):
    value = factor(residual)
    if value != 0:
        raise ArithmeticError(f"{name}: {value}")


r, a, b, y, z = symbols("r a b y z")
R = r**2
A, B = R+a**2, R+b**2
U = A*(1-z) + B*z
# Solve V'(R) = 0 for lambda. Restrict to a² b² < R² for positive Lambda.
lam = (R**2-a**2*b**2)/(R**2*(A+B))
L = 4*lam
f = factor(1-lam*R)
Xa, Xb = factor(1+lam*a**2), factor(1+lam*b**2)
mass2 = factor(f*A*B/R)
poly = (1-lam*y)*(y+a**2)*(y+b**2)-mass2*y
c = factor(4*R*(1-lam*(3*R+a**2+b**2))/(A*B))
other = a**2*b**2/(lam*R**2)
check("root", poly.subs(y, R))
check("multiple root", diff(poly, y).subs(y, R))
check("remaining root", poly + lam*(y-R)**2*(y-other))
check("signed curvature", c - 4*R*lam*(other-R)/(A*B))
print("PASS  repeated root, signed base curvature and third root including triple coalescence")

# Hold Omega at its horizon value when differentiating the co-rotating
# components. The angular part of the Kerr–Schild one-form is -w.
W = z/Xa + (1-z)/Xb
w = Matrix([a*z/Xa, b*(1-z)/Xb])
Omega = Matrix([a*f/A, b*f/B])
D = diag(z/Xa, (1-z)/Xb)
Hy = diag(y+a**2, y+b**2)*D
Uy = U + y-R
G = R*U/(A*B)
F = R/f*(z/A + (1-z)/B)
check("k(chi)", W - (w.T*Omega)[0] - G)
check("g(chi,partial_r)", mass2*G*F/U - G)

# Direct Taylor coefficients as r_ambient = r + epsilon*rho,
# time = v/epsilon. The angular shifts are Omega*time.
tt = -(1-lam*y)*W + (Omega.T*Hy*Omega)[0] + mass2*G**2/Uy
ta = Hy*Omega - mass2*G*w/Uy
check("g(chi,chi)", tt.subs(y, R))
check("first radial derivative", diff(tt, y).subs(y, R))
H = Hy.subs(y, R) + mass2/U*w*w.T
e = Matrix([2*r*a*Xa/A**2, 2*r*b*Xb/B**2])
for i in range(2):
    check("generator orthogonality", ta[i].subs(y, R))
    check("angular shift", 2*r*diff(ta[i], y).subs(y, R) - (H*e)[i])
P = (e.T*H*e)[0]
vv = (diff(tt, y) + 2*R*diff(tt, y, 2)).subs(y, R)
check("dv^2 coefficient", vv - (P-c*G))
print("PASS  co-rotating near-horizon limit including the full dv^2 coefficient")

# Verify the two polar axes in the original primitive period basis.
Delta = f + lam*U
polar = A/Xa*(1-z) + B/Xb*z + lam*z*(1-z)*(A/Xa-B/Xb)**2/(W*f)
check("polar metric", polar - U/Delta)
check("volume in z", U/(4*Delta*z*(1-z))*H.det() - (A*B/(2*r*Xa*Xb))**2)
for i, pole, slope in ((0, 0, 1), (1, 1, -1)):
    check("collapsing norm", H[i, i].subs(z, pole))
    check("mixed coefficient", H[0, 1].subs(z, pole))
    check("primitive angle", (slope*diff(H[i, i], z)-U/Delta).subs(z, pole))
print("PASS  polar metric, constant volume density and both primitive 2pi periods")

# Recover all reduced scalar data, with the volume coordinate x = 1-2z.
x = 1-2*z
M = R*(A+B)/(2*A*B)
slope = R*(A-B)/(2*A*B)
Q = 4*G*Delta*(1-x**2)/U
check("mean", M - 1/(2*f))
check("warp", G-M-slope*x)
check("Dirichlet function", Q - (1-x**2)*(c+3*L*M+L*slope*x))
check("rotation norm", P-c*G-(c+2*L*M)*(M**2-slope**2)/G)
u, v = (H*e/G).applyfunc(factor)
twist = factor((v*diff(u, z)-u*diff(v, z))*2*r*Xa*Xb/(A*B))
check("rotation constant", twist*G**3 - 16*a*b*r/(A*B*(A+B)))
K = 8*M*(M**2-slope**2)*(c+2*L*M)*((c+L*M)**2-L**2*slope**2)
check("angular integral", (twist*G**3)**2-K)
print("PASS  G, Q, P and K including equal spins, a single spin and signed c")

# The inverse recovers the individual squared spins, even when b = 0.
s, t = factor(slope/M), factor(c/M)
den = factor(t+2*L)
check("radius inverse", 2*(1-s**2)/den - R)
for sign, spin in ((1, a), (-1, b)):
    check("spin inverse", 2*(1+sign*s)**2*(t+L*(1+sign*s))/den**2-spin**2)
print("PASS  round trip to the original squared horizon radius and both squared spins")
