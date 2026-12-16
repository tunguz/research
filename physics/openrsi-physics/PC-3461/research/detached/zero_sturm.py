"""Exact identities for zero_sturm.md. Requires SymPy, no numerical input."""
import sympy as s

if not __debug__:
    raise RuntimeError("Run without -O.")

r = s.Rational
Q, R, G, L, J, F, H = variables = s.symbols("Q R G L J F H")
P = G * L
K = G * P**2 * J
rhs = (R, 6*G-2, G*F/Q, L*(H-2*F)/Q, J*(F-2*H)/Q, 2*G-2+L, 4*G-2+J)
energy = R*(F+H)-F**2+F*H-H**2-Q*(6*G+L+J-4)


def dx(f):
    return s.cancel(sum(s.diff(f, v)*d for v, d in zip(variables, rhs)))


def check(f):
    d = s.cancel(f)
    assert d == 0, d


def on_energy(f):
    # Prove polynomial divisibility, including where F + H = 0.
    num, den = s.fraction(s.cancel(f))
    assert not den.subs({Q: 1, G: 1, L: 1, J: 1}).free_symbols
    _, remainder = s.reduced(num, [energy], *variables, domain=s.QQ)
    check(remainder)


check(dx(K))
check(dx(energy))
M = s.Matrix([[r(1,2),1,0,0], [1,r(4,3),1,0], [0,1,-2,1], [0,0,1,-2]])
n = s.Matrix([-6,3,2,1])
sigma = r(2,3)*n
C = s.Matrix([-4*Q,6*Q*G,Q*L,Q*J])
c = s.Matrix([Q*dx(t)/t for t in C])
h = s.Matrix([z*Q/t for z,t in zip(sigma,C)])
assert M*n == s.zeros(4,1)
check(n.dot(c))
for ci,ci_dot in zip(c,M*C):
    check(Q*dx(ci)-ci_dot)
source = [-t*Q*dx(j) for t,j in zip(C,h)]
check(sum(source))
b1 = -F/(3*Q*P)
b2 = -2*(F-2*H)/(3*Q*L*J)
for i,b in enumerate((0,b1,-b2),1):
    check(sum(source[i:]) - b*C[i-1]*C[i])
print("PASS  length source, logarithmic dynamics and all three primitive equations")

S = G*P/(12*K)*(-dx(F/Q)+(F/Q)*((H-F)/Q))
W = dx(dx(dx(G)))/G
on_energy(dx(b1)-4*J*S)
on_energy(dx(b2)-24*G*S)
on_energy(dx(S)+G*P*W/(12*K))
a, b, lam, chi_x, Ap, Bp, X, Z = s.symbols("a b lam chi_x Ap Bp X Z")
A = 6*Q**2*P*a
B = Q**2*L*J*b
D = Q**2*P*J
check(4*J*A+24*G*B-24*D*(a+b))
check(-D*(a+b)**2 + 8*lam*S*D*(a+b)
      - (chi_x**2/D+2*chi_x*(a+b-4*lam*S)+16*lam**2*D*S**2).subs(
          chi_x, -D*(a+b-4*lam*S)))
on_energy(8*dx(S)*Q*D + r(2,3)*Q**3*W)
print("PASS  source derivatives, completed square and mode coefficient")

z = s.Matrix([Z,Z+X,Z+X-Ap/(6*Q*P)+lam*b1,
              Z+X-Ap/(6*Q*P)+lam*b1+Bp/(Q*L*J)-lam*b2])
interior = sum(ni*(ci-R)*zi for ni,ci,zi in zip(n,c,z))+lam*n.dot(h)
m0 = -6+1/G+8/(3*L)+2/(3*J)+F**2/(Q*P)+2*(F-2*H)**2/(3*Q*L*J)
check(interior + r(3,2)*(b1*Ap+b2*Bp)-lam*m0)
on_energy(36*dx(S)*Q*D+3*Q**3*W)
m = s.Symbol("m")
check(-6+1/m+4/(3*(1-m))+1/(3*(1-2*m))
      - (1-3*m)**2*(3-4*m)/(3*m*(1-m)*(1-2*m)))
print("PASS  angular variation, length coefficient and strict mean bound")

E = 2*(L+G+1-6*P)/(3*P)
check(-(2*G-2+L)/(3*P)+1/G+4/(3*L)-4-E)
kappa, z0 = s.symbols('kappa z0')
d0 = kappa**2*z0 + lam*(1/(3*G)-1)
d1 = kappa**2*(z0-2*a) + lam*(-(2*G-2+L)/(3*P)+4/(3*L)-1)
check(3*d0+d1-(2*kappa**2*(2*z0-a)+lam*E))
print("PASS  moving-length endpoint trace")

# Scalar operator conjugation and the homogeneous reference null direction.
Z = 3*Q**2*G
check(-2*Q*dx(Z)/Z+R+F+3*R+F)
check((-Q*dx(dx(Z))+(R+F)*dx(Z))/Z+4-6*G-(10-20*G-L))
x = s.Symbol('x')
q, g, l, j = r(5,14)*x*(1-x), r(3,14), r(11,7), r(8,7)
a = r(6,7)*(x-r(1,2))
z = a/2
check(-q*a.diff(x,2)-3*q.diff(x)*(a.diff(x)-j)+(4-20*g)*a+2*z)
check((3*q.diff(x)+a).diff(x)+6*g)
check(-q*z.diff(x,2)-3*q.diff(x)*z.diff(x)+(10-20*g-l)*z-2*l*a)
print("PASS  scalar coercivity transformation and homogeneous trial")
