"""Exact algebra for ADS_COMPONENTS.md.

Run with Python and SymPy.  The compactness, continuation, regularity,
and maximum-principle arguments are separate mathematical proofs.
"""

import sympy as sp


def check(label, expression):
    value = sp.cancel(expression)
    if value != 0:
        raise ArithmeticError(f"{label} failed: {sp.factor(value)}")


def jet_checks():
    # Variables of a general regular scalar jet at an interior point.
    # No use of log P or division by P in this calculation.
    Q, R, G, T, Y, W = sp.symbols("Q R G T Y W")
    coords = Q, R, G, T, Y, W
    field = R, 6*G-2, T, Y, G*W, -(3*R*W+10*Y)/Q

    def derivative(h):
        return sp.cancel(sum(d * sp.diff(h, u) for u, d in zip(coords, field)))

    a = Q*T/G
    L = derivative(a) + 2-2*G
    P = G*L
    K = G*(P*derivative(Q*derivative(P)) - Q*derivative(P)**2) - 2*G**2*P**2 + P**3
    check("conservation of K", derivative(K))
    check("axis jet value of K", K.subs(Q, 0) -
          (2*G*P*(R**2*Y+2*(1-G)*(P-G))).subs(Q, 0))

    # Z = P sqrt(G/Q). After division by sqrt(G/Q), its dot derivative
    # (dot = Q d/dx) acts on P by D below.
    def D(p):
        return sp.cancel(Q*derivative(p) + (a-R)*p/2)

    V = (R**2+6*R*a-3*a**2)/4 - Q*(6*G+L-4)
    check("linear equation for Z", D(D(P)) - (V-Q*L/2)*P)
    check("K in terms of Z", K - (G/Q)*(V*P**2 - D(P)**2))


def limiting_checks():
    x, Q, R, G, c, alpha, k, h, u = sp.symbols("x Q R G c alpha k h u")
    a = (R-4*x)/3
    C = R**2-2*R*x-2*x**2-sp.Rational(3, 2)*Q*(6*G-4)

    def derivative(H):
        return sp.cancel(sp.diff(H, x) + R*sp.diff(H, Q) +
                         (6*G-2)*sp.diff(H, R) + G*a/Q*sp.diff(H, G))

    check("first integral on L=0", derivative(C))
    check("constant coefficient on L=0",
          (R**2+6*R*a-3*a**2)/4-Q*(6*G-4)-2*C/3)
    check("axis value of C", C.subs({Q: 0, x: (1-3*alpha)*R/4}) -
          3*R**2*(1+6*alpha-3*alpha**2)/8)
    Y = derivative(derivative(G))
    check("inflections on L=0",
          Q*derivative(Y)+(2*R-a)*Y+2*derivative(G))

    # Relative to kappa=1 at the initial double zero of G.
    for T, beta, r in [(sp.Rational(3, 2), 1, -sp.Rational(1, 2)),
                       (sp.Rational(5, 2), 2, -1)]:
        X = T-sp.Rational(5, 4)
        check("terminal slope", C.subs({Q: 0, R: r, x: X})-sp.Rational(3, 8))
        check("terminal exponent", a.subs({R: r, x: X})/r-beta)

    check("integral kernel", sp.integrate((12*u-10)*u**2, (u, 0, 1)) +
          sp.Rational(1, 3))
    check("saddle", h**2*(k+c)**2 - h**2*(k-c)**2 - 4*h**2*k*c)


def degenerate_checks():
    q, r, G, u, L, z = sp.symbols("q r G u L z")
    nu = (sp.sqrt(5)-1)/2
    check("cancellation in large-x expansion", (2+nu)*(1-nu)-1)
    scaled = sp.Matrix([r-2*q, 6*G-2-r, G*u/q, 2*G-2+L-u,
                        L*((2*r-2)/3-2*u)/q])
    point = {q: 2, r: 4, G: 1, u: 0, L: 0}
    for c in scaled.subs(point):
        check("equilibrium", c)
    jac = scaled.jacobian((q, r, G, u, L)).subs(point)
    check("spectrum", jac.charpoly(z).as_expr() -
          (z+2)*(z+1)*(z+1+nu)*(z-nu)*(z-1))
    half = sp.Rational(1, 2)
    for eigenvalue, v in (
        (nu, [6/((1+nu)*(2+nu)), 6/(1+nu), 1, 2*nu, 0]),
        (1, [half, 3*half, half, 1, 1]),
    ):
        for c in (jac-eigenvalue*sp.eye(5))*sp.Matrix(v):
            check("growing eigenvector", c)


if __name__ == "__main__":
    jet_checks()
    limiting_checks()
    degenerate_checks()
    print("AdS component identities verified exactly")
