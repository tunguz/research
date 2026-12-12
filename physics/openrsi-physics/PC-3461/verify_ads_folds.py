"""Algebra for central scattering and projection folds in ADS_FOLDS.md."""
import sympy as s


def check(lhs, rhs=0):
    residual = s.factor(s.trigsimp(lhs-rhs))
    assert residual == 0, residual


rho, c, b, k = s.symbols("rho c b k", real=True)
d = s.sqrt(1-rho**2)
P = s.Matrix([[1, rho], [0, d]])
J = s.diag(1, -1)
B = s.Matrix([[0, 1], [-1, 0]])
S = P.inv()*B*P
T = (J*P*J).inv()*B*(J*P*J)
assert (S-s.Matrix([[rho, 1], [-1, -rho]])/d).applyfunc(s.simplify).is_zero_matrix
assert (T+J*S*J).applyfunc(s.simplify).is_zero_matrix
M = (c*s.eye(2)-s.I*b*S)*(c*s.eye(2)+s.I*b*T)
check(s.trace(M), 2*c**2-2*b**2*(1+rho**2)/(1-rho**2))
check(s.trace(M).expand().subs(c**2, 1+b**2).subs(rho, 1/s.sqrt(1+b**2)), -2)

# Differentiate with a = tanh t, V = sech^2 t.
a, Y, W = s.symbols("a Y W")
V = 1-a**2
D = k**2-V/4


def deriv(expr):
    return s.expand(V*s.diff(expr, a) + W*s.diff(expr, Y) - D*Y*s.diff(expr, W))


U = (k**2+s.Rational(5, 4))*V-2*V**2
check(V*(W-a*Y/2)**2-U*Y**2,
      deriv(V*Y*W - (deriv(V)+V*a)*Y**2/2))
check(deriv(deriv(V)*Y**2-2*V*Y*W+2*a*(W**2+D*Y**2)), 4*U*Y**2)

# Logarithmic derivative of the explicit amplitude factor.
x = s.symbols("x", real=True)
phase = -s.atan(rho*s.cos(x)/d)
check(s.diff(phase, x), rho*d*s.sin(x)/(1-rho**2*s.sin(x)**2))
expr = s.log(1+rho*s.sin(x))+phase/k
check(s.diff(expr, x),
      rho*((1-rho*s.sin(x))*s.cos(x)+d*s.sin(x)/k)/(1-rho**2*s.sin(x)**2))
check(s.diff(s.cot(x)-rho*s.cos(x), x), -1/s.sin(x)**2+rho*s.sin(x))
print("All central scattering, virial and fold identities verified.")
