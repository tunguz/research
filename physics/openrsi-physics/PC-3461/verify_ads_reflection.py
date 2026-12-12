"""Cap reflection and double-end identities in ADS_REFLECTION.md."""
import sympy as s


def check(lhs, rhs=0):
    error = s.trigsimp(s.factor(lhs-rhs))
    assert error == 0, error


x, m, c = s.symbols("x m c")
g = m+c*x
q = x**2*(3*m-1+c*x)
p = g+(1-2*m)*m**2/g
check(2*g-2+p/g, s.diff(q*s.diff(g, x)/g, x))
check(s.diff(q, x, 2), 6*g-2)
check(s.diff(g*g*p, x), c*(3*g*g+(1-2*m)*m**2))

L = 2*(1-m)
J = 2*(1-2*m)
check(6*m+L+J-4)
check(6*m-3*L+3*J)
check(3*m-(L+J)/2, 2*(3*m-1))

# Coordinates are u, tau, h_0. The determinant is the contact volume coefficient.
t = s.symbols("tau")
alpha = s.Matrix([[-s.cos(t), 4*s.sin(t), 2*s.sqrt(3)*s.sin(t)]])
check(alpha.col_join(s.Matrix([[0, 1, 0]])).col_join(s.diff(alpha, t)).det(), -2*s.sqrt(3))
q, r, y, p, a, du, dh, dp = s.symbols("q r y p a du dh dp")
flux = q*(2*dp+6*y*dh-(r-p/2)*du)
reverse = flux.subs({q:q/a, r:-r, p:-p, y:-y, dp:-dp}, simultaneous=True)
check(reverse, -flux/a)
print("Double end, homogeneous points and cap reflection formula verified.")
