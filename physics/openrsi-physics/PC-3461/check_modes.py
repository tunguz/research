"""Exact algebra checks for the affine bifurcations of PC-3461.

Run with Python and SymPy. These checks cover the operator identities, a
finite sample of modes and a Taylor expansion. The existence of the branch
and the spectral comparison require separate analytic arguments.
"""

import sympy as sp


x, t, b = sp.symbols("x t b", real=True)


def check_zero(expr, name):
    # All cleared denominators are nonzero on the regular open interval.
    numerator = sp.expand(sp.together(expr).as_numer_denom()[0])
    if numerator != 0:
        raise ArithmeticError(f"{name} has nonzero numerator {sp.factor(numerator)}")


def operator(Q, w):
    return -Q*w.diff(x, 2) - 4*Q.diff(x)*w.diff(x) - sp.Rational(14, 3)*Q.diff(x, 2)*w


def potential(Q):
    return Q.diff(x)**2/(16*Q) - Q.diff(x, 2)/12


def check_liouville():
    # d/ds = sqrt(Q) d/dx in the interior.
    Q = sp.Function("Q", positive=True)(x)
    w = sp.Function("w")(x)
    z = Q**sp.Rational(7, 4)*w
    z_ss = Q*z.diff(x, 2) + Q.diff(x)*z.diff(x)/2
    check_zero(-z_ss + 35*potential(Q)*z - Q**sp.Rational(7, 4)*operator(Q, w),
               "Liouville transformation")

    q = (1 - x**2)*(1 - t*x)
    U = potential(q)
    check_zero(U - sp.S(1)/6 - (t*x**2 - 2*x + t)**2/(16*q), "minimum of U")
    check_zero(q*U.diff(x)**2 - 16*(U - sp.S(1)/6)*((U + sp.S(1)/12)**2 - t**2/16),
               "equation for U_s squared")
    print("PASS  Liouville transformation and both cubic potential identities")


def check_affine():
    G = (1 - b)/3 + b*t*x
    Q = b*(1 - x**2)*(1 - t*x)
    P = G*((Q*G.diff(x)/G).diff(x) + 2*(1 - G))
    G_ends = G.subs(x, -1)*G.subs(x, 1)
    p = G + (1 + 2*b)*G_ends/(3*G)
    check_zero(Q.diff(x, 2) + 2 - 6*G, "affine Q")
    check_zero(P - p, "affine P")
    K = G*p**2*(Q*p.diff(x)/p).diff(x) - 2*G**2*p**2 + p**3
    expected = (8*(1 - b)*(1 + 2*b)*((b + 2)**2 - 9*b**2*t**2)
                *((1 - b)**2 - 9*b**2*t**2)/729)
    check_zero(K - expected, "affine angular constant")
    print("PASS  affine reconstruction of Q, P and K")


def check_homogeneous():
    for n in range(13):
        N = n*(n + 7)
        m = sp.Rational(N + 6, 3*N + 28)
        q = 1 - x**2
        p = sp.jacobi(n, 3, 3, x)
        p = p/p.subs(x, -1)
        check_zero(operator(q, p) - (N + sp.Rational(28, 3))*p, f"mode {n}")
        check_zero(operator((1 - 3*m)*q, p) - sp.Rational(10, 3)*p, f"seed {n}")
    print("PASS  normalized Jacobi modes and homogeneous seeds for n = 0 through 12")


def check_second_order():
    # n = 1, W(-1) = e, G'(0) = 0. Constant terms in G at order e²
    # are undetermined to this order. Choose zero for the test.
    e = sp.symbols("e")
    g1 = -sp.Rational(415, 386672) + (6*x**2 - 7*x**4)/624
    g2 = x**2*(21879*x**6 - 65650*x**4 + 60744*x**2 - 27318)/348004800
    w2 = x*(x**2 - 1)*(3157*x**2 - 993)/85800
    G = sp.Rational(7, 26) + e*g1 + e**2*g2
    W = -e*x + e**2*w2
    integral = sp.integrate(sp.integrate(-2 + 6*G, x), x)
    Q = integral - integral.subs(x, 1)  # G is even.
    check_zero(Q.subs(x, -1), "left endpoint")
    check_zero(Q.subs(x, 1), "right endpoint")
    check_zero(W.subs(x, -1) - e, "amplitude")
    check_zero(G.diff(x).subs(x, 0), "central slope")
    residuals = (Q.diff(x, 2) + 2 - 6*G, G.diff(x, 3) - G*W,
                 Q*W.diff(x) + 3*Q.diff(x)*W + 10*G.diff(x, 2))
    for index, residual in enumerate(residuals):
        polynomial = sp.Poly(residual, e)
        for power in range(3):
            check_zero(polynomial.nth(power), f"equation {index}, order {power}")
    print("PASS  original undifferentiated system through second order for n = 1")


if __name__ == "__main__":
    check_liouville()
    check_affine()
    check_homogeneous()
    check_second_order()
