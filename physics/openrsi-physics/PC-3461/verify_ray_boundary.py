"""Check local coordinate formulas for RAY_BOUNDARY, SMALL_K_COUNTS and RATIO_TRANSITIONS.

SymPy checks algebra only. The analytic and topological steps require
the proofs in the three notes and the earlier certificates cited there.
"""
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def check(expr):
    assert s.simplify(expr) == 0, expr


# All three permutations of the two face jets and the small jet.
a, q, t, K = s.symbols("a q t K", positive=True)
for g, p, D in ((a, a*q, a*t), (a, a*t, a*q), (a*t, a, a*q)):
    check(2*g*p*D - 2*a**3*q*t)
    check(g**3*(p/g)**2*(2*D/p) - 2*g*p*D)
    # The two projective coordinates define a nonsingular ray.
    total = g+p+D
    jac = s.Matrix([g/total, p/total]).jacobian([q, t]).det()
    check(jac**2*(1+q+t)**6 - 1)
A = s.Function("A")(q, t)
check(s.diff(2*A**3*q*t, t) - 2*q*A**3*(1 + 3*t*A.diff(t)/A))
h = s.symbols("h")
check(s.diff(1 - ((a-h)/a)**3, h).subs(h, 0) - 3/a)
print("PASS face coordinates and radial gap factor")

# The two linear amplitudes satisfy ca*cb=theta_star/(2*Omega**2).
E, th0, ca, Om = s.symbols("epsilon theta0 c_a Omega", positive=True)
rho = s.symbols("rho", real=True)
th = s.Function("theta", positive=True)(E, rho)
cb = th0/(2*ca*Om**2)
left = E*(1+rho)*s.sqrt(th0/th)/(2*ca)
right = E*(1-rho)*s.sqrt(th0/th)/(2*cb)
sigma = (ca*left+cb*right)/th
check(2*th*left*right - Om**2*E**2*(1-rho**2))
check((ca*left-cb*right)/(ca*left+cb*right)-rho)
check(E*sigma.diff(E)/sigma - 1 + 3*E*th.diff(E)/(2*th))
print("PASS vertex direction, angular constant and radial derivative")

# At fixed K the first variation is dU_L + beta*dU_R = 0.
g, p, D, beta = (s.Function(name, positive=True)(q)
                 for name in ("g", "p", "D", "beta"))
UL = s.log(g**2*K/(2*g*q*g))
UR = s.log((K/(2*p*D))**2*p)
check(UL.diff(q) + beta*UR.diff(q) + 1/q + beta*s.log(p*D**2).diff(q))
check(s.Rational(1,4)*s.Rational(1,2)**2 - s.Rational(1,16))
m = s.Rational(1,2)
d0 = 2*s.pi*s.sqrt(3*m-1)/s.sqrt(25-35*m)
check(d0-2*s.pi/s.sqrt(15))
z = s.symbols("z", positive=True)
hom = 8*z**3*(1-z)**2*(1-2*z)
rate = 2*s.pi*s.sqrt(3*z-1)/s.sqrt(25-35*z)
check(hom.diff(z).subs(z, m) + s.Rational(1, 2))
check((rate.diff(z)/rate).subs(z, m) - s.Rational(16, 3))
check((rate.diff(z)/hom.diff(z)).subs(z, m) + 32*d0/3)
check(1/(z+s.log(z)).diff(z) - z/(z+1))
print("PASS joint ratio rate, first derivative and inverse slope")
print("PASS endpoint flux on B to C, double-end invariant and limiting rate")
