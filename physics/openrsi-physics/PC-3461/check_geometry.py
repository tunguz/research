"""Exact reduction, affine and Kerr-(A)dS identities for PC-3461, with signed c."""
from sympy import cancel, diff, factor, symbols


def check(name, expression):
    residual = cancel(expression)
    if residual != 0:
        raise AssertionError(f"{name}: {factor(residual)}")


x, c, L, m, a = symbols("x c Lambda m a")


def check_reduction():
    # Independent jets. Only the second reduction assumes Q'' = -2c - 6 Lambda G.
    g, g1, g2, g3, g4, q, q1, q2, q3 = symbols("G G1 G2 G3 G4 Q Q1 Q2 Q3")
    jets = {g: g1, g1: g2, g2: g3, g3: g4, q: q1, q1: q2, q2: q3}

    def d(value):
        return cancel(sum(diff(value, key)*slope for key, slope in jets.items()))

    A = q/g
    u = g1/g
    p = -g*d(g*d(A)) - 4*L*g**2
    det_b = 2*d(u) + u**2 - (p/g**2 + 2*L)/A
    identity = d(q**2*det_b) + q*(2*L*g*d(A)/A + (p*d(A)/A-d(p))/g)
    check("signed constant from angular determinant", identity - 2*q*(q3+6*L*g1))
    jets[q1] = -2*c-6*L*g
    p = p.subs(q2, jets[q1])
    check("P from angular trace", p - g*d(q*u) - 2*g*(c+L*g))
    radial = d(g*d(p)) + (2*g2 - g1**2/g)*p
    check("fourth order equation", radial - g**2/q**2*(d(q**3*g3/g) - 10*L*q**2*g2))


check_reduction()
print("PASS  signed constant, angular trace and radial reduction")

# The affine ODE solution. The sign conditions follow by inspecting the factors.
G = m + a*x
Q = (1-x**2)*(c + 3*L*m + L*a*x)
delta = m**2 - a**2
P = c*G + (c+2*L*m)*delta/G
check("Q equation", diff(Q, x, 2) + 2*c + 6*L*G)
check("P reconstruction", P - G*diff(Q*a/G, x) - 2*G*(c+L*G))
check("monotonicity of GP", diff(G*P, x) - 2*c*a*G)
for i in (-1, 1):
    check("axis P", P.subs(x, i) - 2*m*(c+L*m-i*L*a))
    check("axis Q slope", diff(Q, x).subs(x, i) + 2*i*(c+3*L*m+i*L*a))
K = 8*m*delta*(c+2*L*m)*((c+L*m)**2 - L**2*a**2)
check("angular integral", G*P**2*diff(Q*diff(P, x)/P, x) + 2*L*G**2*P**2 + P**3 - K)
check("norm of h", (Q*a**2/G + P) / G**2 + L - (L*a**2+2*c*m+3*L*m**2)/G**2)

# For L > 0 and a > 0, equality at the rotating axis means P(1)=0.
edge = {c: L*(a-m)}
check("single rotation K", K.subs(edge))
check("single rotation P slope", diff(P, x).subs(edge).subs(x, 1) + 2*a*L*(m-a))
check("single rotation norm", ((Q*a**2/G + P) / G**2 + L).subs(edge) - L*(m+a)**2/G**2)
print("PASS  affine reconstruction, axis factors, angular integral and single rotation")

# Gibbons, Lu, Page and Pope (hep-th/0404008), Eqs. (2.3)-(2.7).
# R=r^2, z=sin^2(theta), A,B are rotation parameters, mu=2*mass.
R, z, A, B, mu = symbols("R z A B mu")
lam = L/4
f = 1-lam*R
U = R + A**2*(1-z) + B**2*z
V = f*(R+A**2)*(R+B**2)/R
XiA, XiB = 1+lam*A**2, 1+lam*B**2
W = z/XiA + (1-z)/XiB
F = R/f*(z/(R+A**2) + (1-z)/(R+B**2))
omegaA, omegaB = f*A/(R+A**2), f*B/(R+B**2)
kA, kB = -A*z/XiA, -B*(1-z)/XiB
k_chi = W + omegaA*kA + omegaB*kB
check("V=U/F", V*F-U)
check("Kerr-Schild contraction", k_chi - f*F)
check("horizon warp", V/U*F*k_chi - R*U/((R+A**2)*(R+B**2)))
check("double root", R**2*diff(V, R) - R**2*(1-lam*(2*R+A**2+B**2)) + A**2*B**2)
dA, dB = (R+A**2)/XiA, (R+B**2)/XiB
for label, background, component in (
    ("time", -f*W, W),
    ("angle A", omegaA*dA*z, kA),
    ("angle B", omegaB*dB*(1-z), kB),
):
    check("generator vs "+label, background + mu/U*k_chi*component - (mu-V)/U*k_chi*component)

# Evaluate the induced metric at mu=V and check its volume element.
Delta = f + lam*U
polar = dA*(1-z) + dB*z + lam*z*(1-z)*(dA-dB)**2/(W*f)
angular_det = (dA*z + V/U*kA**2)*(dB*(1-z) + V/U*kB**2) - (V/U*kA*kB)**2
check("theta coefficient", polar - U/Delta)
check("determinant", U/Delta*angular_det - (dA*dB)**2*z*(1-z)/R)
print("PASS  Kerr-Schild generator, warp, extremality and horizon determinant")

# Inverse parameters. s=|a|/m, t=c/m, M is the mean of the Kerr warp.
s, t = symbols("s t")
radius = 2*(1-s**2)/(t+2*L)
M = cancel(1/(2*(1-lam*radius)))
u, v = M*(1-s), M*(1+s)
AA, BB = cancel(radius*(1-u)/u), cancel(radius*(1-v)/v)
check("v upper bound", 1-v - (1-s)*(t+L*(1-s))/(2*t+3*L+L*s**2))
for sign, squared in ((1, AA), (-1, BB)):
    check("Xi factor", 1+lam*squared - (t+3*L+sign*L*s)/(2*M*(t+2*L)))
check("degenerate root", radius**2*(1-lam*(2*radius+AA+BB)) - AA*BB)
check("signed base constant", 4*radius*(1-lam*(3*radius+AA+BB))/((radius+AA)*(radius+BB)) - M*t)
rho2 = cancel(radius + AA*(1+x)/2 + BB*(1-x)/2)  # x=cos(2 theta)
warp = cancel(radius*rho2/((radius+AA)*(radius+BB)))
check("affine warp", warp - M*(1+s*x))
q_kerr = 4*(1-x**2)*warp*(1-lam*radius+lam*rho2)/rho2
check("volume coordinate Q", q_kerr - (1-x**2)*M*(t+3*L+L*s*x))
print("PASS  inverse rotation parameters, sign factors, signed base constant, G and Q")
