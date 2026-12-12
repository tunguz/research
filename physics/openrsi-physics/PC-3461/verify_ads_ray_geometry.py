"""Exact identities in ADS_RAY_CRITICAL.md and ADS_RAY_MULTIPLICITY.md."""
import sympy as s

m, g, K, P, R, w, z, k, gamma = s.symbols("m g K P R w z k gamma", positive=True)
mu, nu, h, f, C, t = s.symbols("mu nu h f C t", real=True)


def check(expr, rhs=0):
    assert s.factor(expr - rhs) == 0, s.factor(expr - rhs)


def angular(M):
    return 8*M**3*(1-M)**2*(1-2*M)


# Weighted radial derivative of the punctured oval.
F = mu*s.sqrt(1+2*mu/15) + C*nu**2
L = 2*(mu+s.Rational(5, 2))*s.diff(F, mu) + 3*nu*s.diff(F, nu)/2
check((L-3*F)*s.sqrt(1+2*mu/15), 5)
M = (1+h)/3
check(s.diff(s.log(2*M**3*(1-M)/angular(M)), h).subs(h, 0), s.Rational(5, 2))
check(s.diff(s.log(M)-s.log(angular(M))/3, h).subs(h, 0), 1)

# Moving rotation basis, with R evaluated on the hyperbolic tangent.
A = s.Matrix([[R, 1/gamma], [-10*m/gamma, -3*R/2]])
S = s.Matrix([[1, 0], [-5*gamma*R/4, w]])
B = (S.inv()*(A*S-S.diff(R)*(2-R**2/2)) -
     s.Matrix([[-R/4, w/gamma], [-w/gamma, -R/4]]))
B = B.subs(m, (w**2+25*gamma**2/4)/10)
for a in B-s.Matrix([[0, 0], [15*gamma*(R**2-4)/(16*w), 0]]):
    check(a)

# Stable and unstable affine data on the projection.
gd, Pd = 1-2*m, (1-m)**2
Ld, Jd = Pd/gd, angular(m)/(gd*Pd**2)
check(1/(Ld*Jd), (1-2*m)/(8*m**3))
check(s.diff(s.log(1/(Ld*Jd)), m), -(3-4*m)/(m*(1-2*m)))
lam = K/(2*g*P)-2*(1-g)*(P-g)
DH = g*s.diff(lam, g) - 2*P*s.diff(lam, P)
check(DH.subs({K:angular(m), g:gd, P:Pd}),
      2*(Pd-gd)+2*(1-gd)*(2*Pd+gd))

# Scalar scattering equation after removal of its first derivative.
om2 = 6-8*m
check(om2-gamma**2/4-(25-35*m)/4, (3*m-1-gamma**2)/4)
first = s.tanh(t)
check(s.simplify(-s.diff(first, t)/2 - first**2/4 +
                 s.S.One/4 + 1/(4*s.cosh(t)**2)))
dz = -2*z*(1-z)
check(dz**2, 4*z**2*(1-z)**2)
check(dz*s.diff(dz, z), 4*z*(1-z)*(1-2*z))
check((1-(1-2*z)**2)/4, z*(1-z))
exp = s.symbols("exp")
check(4*exp*(exp-1)+4*exp+k**2, (2*exp-s.I*k)*(2*exp+s.I*k))
check(4*exp*(exp-1)+8*exp+1, (2*exp+1)**2)
print("All ray-projection and scattering identities verified.")
