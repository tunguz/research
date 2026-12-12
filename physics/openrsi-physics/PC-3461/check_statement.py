"""Exact matrix and axis checks for the PC-3461 comparison in FORMAL_SCOPE.md.

Uses only SymPy and the equations in the research notes. This is independent
of the Lean compiler and does not require access to the gated dataset.
"""
from sympy import Matrix, cancel, diff, eye, factor, symbols, zeros


def check(expr, name):
    result = cancel(expr)
    if result != 0:
        raise ArithmeticError(f"{name}: {factor(result)}")


# General signed c, Lambda. u,v are the logarithmic slopes of G,P.
G, P, Q, R, u, v, omega, k, c, L = symbols("G P Q R u v omega k c Lambda")
H1 = P/G - 2*c - 2*L*G
H2 = k**2/(G*P**2) - P/G - 2*L*G
flow = {G: G*u, P: P*v, Q: R, R: -2*c-6*L*G, omega: k/(G*P**2),
        u: (H1-R*u)/Q, v: (H2-R*v)/Q}


def dx(expr):
    return cancel(sum(diff(expr, var)*slope for var, slope in flow.items()))


D = Q/G
H = Matrix([[P, P*omega], [P*omega, P*omega**2 + D/P]])
check(H.det() - D, "angular determinant")
inv = Matrix([[H[1, 1], -H[0, 1]], [-H[1, 0], H[0, 0]]])/D
if (inv*H-eye(2)).applyfunc(cancel) != zeros(2):
    raise ArithmeticError("inverse angular matrix")
Hp = H.applyfunc(dx)
S = (inv*Hp).applyfunc(cancel)
h = -dx(G)/G
beta = H[:, 0]/G
radial = -dx(dx(D))/(2*D) + dx(D)**2/(4*D**2) - (S*S).trace()/4
rhs = h**2/2 - dx(h) - dx(D)*h/(2*D) + L/D
energy = R*(2*u+v) - Q*(u**2+u*v+v**2) - 2*H1 - H2
check(dx(Q*energy), "conserved radial constraint")
check(radial-rhs-energy/(2*Q), "radial equation")
print("PASS  radial residual is (Q times energy)/(2 Q^2), with conserved numerator")

angular = -(D*Hp).applyfunc(dx)/2 + D*Hp*inv*Hp/2
angular_rhs = beta*beta.T/2 - D*h*Hp/2 + L*H
for i in range(2):
    for j in range(2):
        check(angular[i, j]-angular_rhs[i, j], f"angular equation {i},{j}")
print("PASS  all four ordered angular residuals vanish")

# At a given endpoint let r=D', s=sqrt(P), and hold the rod vector fixed
# under differentiation. Use the signed factor 2s/r, which differs from
# the positive normalization by at most a reversal of the circle.
r, s, dp, dw, oe, om, op, tm, tp = symbols("r s dp dw oe om op tm tp")
endpoint = {Q: 0, P: s**2, omega: oe}
rod = (2*s/r)*Matrix([-oe, 1])
H0 = H.subs(endpoint)
H1_axis = (H.diff(P)*dp + H.diff(omega)*dw + H.diff(Q)*G*r).subs(endpoint)
check(H0.trace() - s**2*(1+oe**2), "positive trace factor")
for index, value in enumerate(H0*rod):
    check(value, f"collapse component {index}")
check(r*(rod.T*H1_axis*rod)[0]-4, "no conical defect")
axes = Matrix([[-om*tm, -op*tp], [tm, tp]])
check(axes.det() - tm*tp*(op-om), "independent axis factor")
print("PASS  trace, collapse, derivative product 4 and axis determinant factors")
