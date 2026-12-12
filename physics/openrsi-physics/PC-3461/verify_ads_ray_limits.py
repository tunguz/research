"""Exact algebra for ADS_RAY_LIMITS.md.  No numerical orbit integration."""
import sympy as s

x, g, m, P, K, L, J, r, p, y, F, h = s.symbols(
    "x g m P K L J r p y F h", positive=True)


def check(left, right=0):
    err = s.factor(left - right)
    assert err == 0, err


def angular(z):
    return 8*z**3*(1-z)**2*(1-2*z)


def jet(z, w, k):
    return k/(2*z*w) - 2*(1-z)*(w-z)


# Initial invariants and their rescaled forms.
k = g**3*L**2*J
check(jet(g, g*L, k), g*(L*J/2 - 2*(1-g)*(L-1)))
check(g**2*g*L/k, 1/(L*J))
check(k/(g*L)**3, J/L)
rs = 6*g-2-r**2/2
D = 6*g+L+J-4
check((6*g-2)+(2*g-L+J)*(-s.S.Half)-D/2, 2*g-J)

# Coordinates at the double end and the terminal homogeneous half-line.
gam2 = 3*m-1
om2 = (25-35*m)/4
gd = 1-2*m
pd = (1-m)**2
G = gd + gam2**2*x
Q = x*(1-gam2*x)**2
check(s.diff(Q, x, 2), 6*G-2)
check(G.subs(x, 1/gam2), m)
check(gam2**2 + 2*gd*(1-gd), pd)
check(pd/gd, (1-m)**2/(1-2*m))
check(angular(m)/(gd*pd**2), 8*m**3/(1-m)**2)
check(jet(gd, pd, angular(m)))
P_rec = s.diff(Q*s.diff(G, x)/G, x)*G + 2*G*(1-G)
check(P_rec, G+gd*m**2/G)
gam = s.symbols("gam", positive=True)
M = s.Matrix([[-2*gam, 1], [-10*m, 3*gam]])
check(M.trace(), gam)
check((M.det()-gam**2/4-om2).subs(gam**2, gam2))
p0 = 2*m*(1-m)
check(jet(m, p0, angular(m)))
dh = g*s.diff(jet(g, P, K), g)-2*P*s.diff(jet(g, P, K), P)
check(dh.subs({g:m, P:p0, K:angular(m)}),
      2*(p0-m)+2*(1-m)*(2*p0+m))
DU = 3*g-L/2-J/2
check(DU.subs({g:m, L:2*(1-m), J:2*(1-2*m)}), 2*gam2)
DH = 6*g-3*L+3*J
check(DH.subs({g:m, L:2*(1-m), J:2*(1-2*m)}))

# Critical-ray coefficients in the two scalings.
b, z, tau, D0 = s.symbols("b z tau D0", real=True)
kc = angular(s.Rational(1, 3))
check(kc, s.Rational(32, 729))
check((s.S.One/3)**3*(s.S(4)/3)**2*s.Rational(2, 3), kc)
mp = (1+b)/3
mm = (1-b)/3
check(s.diff(angular(mp), b).subs(b, 0))
check(-s.diff(angular(mp), b, 2).subs(b, 0)/(2*kc), s.Rational(15, 4))
gc = s.exp(-tau*b**2/3)/3
uc = 4*gc**3/3
for ref, sign in ((mp, -1), (mm, 1)):
    check(s.diff(s.log(gc/ref), b).subs(b, 0), sign)
    check(s.diff(s.log(uc/(2*ref**3*(1-ref))), b).subs(b, 0),
          5*s.Rational(sign, 2))
B = (1-x**2)*D0*(1-z*x)
check(s.diff(B, x, 2).subs(x, -1), -2*D0*(1+3*z))
check((s.Rational(15, 4)*D0**2*(1+3*z**2)).subs(z, -s.S.One/3),
      5*D0**2)
print("All shooting-ray identities verified.")
