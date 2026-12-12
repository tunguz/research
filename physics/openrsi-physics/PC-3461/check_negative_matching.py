"""Independent algebraic checks for the negative-Lambda axis matching test.

Uses exact arithmetic in a regular chart t=1/r with t>0. The proof of
existence of the endpoint germ and its smooth extension is in MATCHING.md.
"""
from sympy import cancel, diff, factor, symbols


def check(name, expr):
    residual = cancel(expr)
    if residual != 0:
        raise ArithmeticError(f"{name}: {factor(residual)}")


t, G, P, K, f, b, q, kappa = symbols("t G P K f b q kappa")
C = -2 + 6*G
H1 = 2*G - 2 + P/G
H2 = 2*G - P/G + K/(G*P**2)
h = 1 - 2*C*t**2

# Start from the radial integrals for Z and t*z, and q=kappa*t*exp(I).
# I' is regular through t=0, and x is inward displacement.
I1 = (1/h - 1)/t
check("regular integrand", I1 - 2*C*t/h)
q1 = q*(1/t + I1)
x1 = 2*q/h
jet = {
    t: 1,
    G: 2*G*f/h,
    P: 2*P*b/h,
    f: ((2*t*H1 - 2*C*t**2*f)/h - f)/t,
    b: ((2*t*H2 - 2*C*t**2*b)/h - b)/t,
    q: q1,
}


def dt(expr):
    return cancel(sum(diff(expr, name)*rate for name, rate in jet.items()))


def dx(expr):
    return cancel(dt(expr)/x1)


# The local solution reconstructs the original x equations with
# arbitrary positive scale kappa. At t=0, q/t -> kappa.
Q = q**2
R = dx(Q)
u = dx(G)/G
v = dx(P)/P
check("inward slope of Q", R - q/t)
check("limiting inward slope of Q", R.subs(q, kappa*t) - kappa)
check("limiting Q/x", Q.subs(q, kappa*t)/(kappa*t**2) - kappa)
check("Q''", dx(R) - C)
check("log G equation", dx(Q*u) - H1)
check("log P equation", dx(Q*v) - H2)
energy = R*(2*u+v) - Q*(u**2+u*v+v**2) - 2*H1 - H2
check("constant flux", dt(Q*energy))
print("PASS  inverse Volterra chart, arbitrary axis scale and reconstruction of the orbit ODE")

# Reversing the inward direction sends r,f,b to their negatives
# while leaving the position (G,P) and scale q unchanged.
r, N, fp, bp = symbols("r N fp bp")


def shell(R, u, v):
    return R*(2*u+v) - u**2-u*v-v**2 - 2*H1-H2


check("axis chart energy", energy - shell(1/t, f, b))
check("shell reversal", shell(-r, -f, -b) - shell(r, f, b))
# The integrating factor exp(-N*s) has been divided out.
check("crossing bound", C-r**2/2-N*(r+N) - (C-(r+N)**2/2-N**2/2))
# Matching implies b+b'=f+f'. The remaining factor is strictly
# positive when N>=3 and all four velocity magnitudes are below 1.
diff_energy = shell(-N, f, b) - shell(N, fp, bp)
check("scalar matching", (2*diff_energy + 3*(f+fp)*(2*N+f+b-fp-bp)).subs(bp, f+fp-b))
print("PASS  orientation reversal, crossing identity and exact scalar matching factorization")

# The length unit multiplies the metric by l^2. Dividing the warp by c
# changes its normalization. Rescale the volume coordinate by alpha.
# The generator basis becomes (e1/c, alpha*c*e2/l^3).
l, c, alpha, Q, k, om, X, A, B, dv, dr, radius = symbols(
    "l c alpha Q k omega dx dphi1 dphi2 dv dr radius")
G1, P1, Q1 = l**2*G/c, l**2*P/c**2, alpha**2*Q/c
k1 = l**3*k/c**3
om1 = alpha*c**2*om/l**3
A1, B1 = c*A, l**3*B/(alpha*c)
old = G*(2*dv*dr-c*radius**2*dv**2) + G*X**2/Q + P*(A+om*B+radius*dv)**2 + Q*B**2/(G*P)
new = G1*(2*dv*c*dr-(c*radius)**2*dv**2) + G1*(alpha*X)**2/Q1 + (
    P1*(A1+om1*B1+c*radius*dv)**2 + Q1*B1**2/(G1*P1))
check("metric after normalization", new - l**2*old)
check("twist after normalization", diff(om1, om)*k/(G*P**2)/alpha - k1/(G1*P1**2))
print("PASS  physical length, warp and volume normalization of the full metric and twist law")

# For an affine solution on [-1,1] before fixing the first slope, compare
# the two triples and the normalized derivatives at both axes.
x, m, a = symbols("x m a")
warp = m + a*x
radial = (1-x**2)*(1-3*m-a*x)
angular = warp + (1-2*m)*(m**2-a**2)/warp
spin = 8*m*(m**2-a**2)*(1-2*m)*((1-m)**2-a**2)
for end in (-1, 1):
    g = warp.subs(x, end)
    p = cancel(angular.subs(x, end))
    slope = diff(radial, x).subs(x, end)
    check("initial warp jet", a*slope - (p-2*g*(1-g)))
    check("initial angular jet", diff(angular, x).subs(x, end)*slope -
          p*(2*g-p/g+spin/(g*p**2)))
    check("zero second derivative", spin/(2*g*p) - 2*(1-g)*(p-g))
    for value in (warp, angular, spin):
        check("opposite axis", value.subs(x, end)-value.subs({x: -end, a: -a}))
print("PASS  explicit affine family at both axes, including orientation reversal")

# Inverse on the admissible affine branch. The positive square root is
# 1+g-4m=1-3m-a, since 3m+|a|<1.
gminus = m-a
pminus = 2*m*(1-m-a)
check("affine inverse discriminant", (1+gminus)**2-4*pminus-(1-3*m-a)**2)
check("affine inverse root", (1+gminus-(1-3*m-a))/4-m)
check("affine locus", spin - 4*gminus*pminus*(1-gminus)*(pminus-gminus))
print("PASS  affine locus in first-axis parameters and inverse discriminant")
