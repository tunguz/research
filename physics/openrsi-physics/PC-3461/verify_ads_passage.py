"""Exact algebra for ADS_PASSAGE.md, using SymPy.

Analytic estimates and the topological arguments are separate proofs.
"""

import sympy as sp


def check(label, expression):
    value = sp.cancel(expression)
    if value != 0:
        raise ArithmeticError(f"{label} failed: {sp.factor(value)}")


def reduced_flow():
    Q, R, G, a, d, L, K = sp.symbols("Q R G a d L K")
    J = K/(G**3*L**2)
    X = R-sp.Rational(3, 2)*d
    r, u, q, b = R/X, a/X, Q/X**2, K/L**2
    v = (2*r-2)/3
    chi = 1-sp.Rational(3, 2)*J
    ell = v-2*u
    coords = Q, R, G, a, d, L
    field = R, 6*G-2, G*a/Q, L+2*G-2, J+4*G-2, L*(d-2*a)/Q

    def derivative(h):
        return sp.cancel(sum(y*sp.diff(h, z) for y, z in zip(field, coords)))

    defect = R*(a+d)-a**2+a*d-d**2-Q*(6*G+L+J-4)
    check("energy shell", derivative(defect))
    check("X derivative", derivative(X)-chi)
    check("energy chart", defect/X**2 -
          (r*(u+v)-u**2+u*v-v**2-q*(6*G+L+J-4)))
    check("section time", derivative(L)/L-ell/(q*X))

    def dot(h):
        return sp.cancel(derivative(h)*L/derivative(L))

    check("r flow", dot(r)-q*(6*G-2-chi*r)/ell)
    check("u flow", dot(u)-q*(2*G-2+L-chi*u)/ell)
    check("G flow", dot(G)-G*u/ell)
    check("b flow", dot(b)+2*b)


def linear_analysis():
    nu = (sp.sqrt(5)-1)/2
    phi = 1+nu
    r, G, u, s, b = sp.symbols("r G u s b")
    v = (2*r-2)/3
    J = b/G**3
    chi = 1-sp.Rational(3, 2)*J
    ell = v-2*u
    q = (r*(u+v)-u**2+u*v-v**2)/(6*G+s+J-4)
    flow = sp.Matrix([q*(6*G-2-chi*r)/ell, G*u/ell,
                      q*(2*G-2+s-chi*u)/ell, s, -2*b])
    point = {r: 4, G: 1, u: 0, s: 0, b: 0}
    for item in flow.subs(point):
        check("equilibrium", item)
    jac = flow.jacobian((r, G, u, s, b)).subs(point)
    half = sp.Rational(1, 2)
    columns = (
        (nu, [6/(1+nu), 1, 2*nu, 0, 0]),
        (1, [3*half, half, 1, 1, 0]),
        (-1, [1, 0, 0, 0, 0]),
        (-phi, [-6/nu, 1, -2*phi, 0, 0]),
        (-2, [-6, 0, 0, 0, 1]),
    )
    for eigenvalue, vector in columns:
        for c in (jac-eigenvalue*sp.eye(5))*sp.Matrix(vector):
            check("section eigendirection", c)
    check("second irrational exponent", phi+nu-sp.sqrt(5))

    # Coefficient of the w^(p-2m) term of
    # ((w^2-1) f')' = f for the constant half-line.
    p, m = sp.symbols("p m")
    ratio = (p-2*m+2)*(p-2*m+1)/((p-2*m)*(p-2*m+1)-1)
    check("Legendre recurrence asymptotic", sp.limit(m*(ratio-1), m, sp.oo)+1)
    check("Legendre roots", nu*(nu+1)-1)
    check("other Legendre root", phi*(phi-1)-1)


def half_line():
    x, R, Q, G = sp.symbols("x R Q G")
    a = (R-4*x)/3
    C = R**2-2*R*x-2*x**2-sp.Rational(3, 2)*Q*(6*G-4)
    P = 2*Q-x*R

    def derivative(h):
        return sp.cancel(sp.diff(h, x)+R*sp.diff(h, Q)+
                         (6*G-2)*sp.diff(h, R)+G*a/Q*sp.diff(h, G))

    check("comparison operator", Q*derivative(derivative(P)) -
          sp.Rational(4, 3)*(R-x)*derivative(P)+(6*G-4)*P+4*C/3)
    z = sp.symbols("z")
    check("test of a zero", C.subs({Q: x*R/2}).subs(R, z*x)/x**2 -
          (z**2+(1-sp.Rational(9, 2)*G)*z-2))
    b, u = sp.symbols("b u")
    v = b-(R-u)/2
    X = R-sp.Rational(3, 2)*(b+u)
    check("intrinsic shift", X-(R-3*u)/4+3*v/2)
    check("incoming stable coefficient", R-4*X-3*u-6*v)
    c, e, rho, omega = sp.symbols("c e rho omega")
    jac = sp.Matrix([c*e*rho, omega**2*e**2*(1-rho**2)]).jacobian([e, rho])
    check("passage Jacobian", jac.det()+2*c*omega**2*e**2)


if __name__ == "__main__":
    reduced_flow()
    linear_analysis()
    half_line()
    print("AdS passage identities verified exactly")
