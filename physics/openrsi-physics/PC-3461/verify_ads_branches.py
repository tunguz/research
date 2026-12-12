"""Exact algebra for BRANCH_TOPOLOGY.md. Run with Python and SymPy.

This checks transformations, recurrences and polynomial coefficients. The
compactness, convergence, bifurcation and graph arguments are separate proofs.
"""
import sympy as sp


R = sp.Rational
x = sp.Symbol("x")
A = 1 - x**2
K_STAR = R(32, 729)


def exact_zero(expr, label):
    reduced = sp.factor(sp.together(expr))
    assert reduced == 0, (label, reduced)


def integral(poly):
    """Integrate a polynomial on [-1,1] using rational moments."""
    return sum(c * R(2, j + 1) for (j,), c in sp.Poly(poly, x).terms() if j % 2 == 0)


def check_gap():
    g, k, angular, m = sp.symbols("g k L m", positive=True)
    rho = (k / K_STAR)**R(1, 3)
    total = angular + k / (g**3 * angular**2)
    minimizer = (2*k)**R(1, 3) / g
    exact_zero(total.diff(angular).subs(angular, minimizer), "stationary value")
    exact_zero(total.subs(angular, minimizer) - 2*rho/(3*g), "source minimum")
    exact_zero((3*g-1)**2/g - (1-rho)/g - R(3, 2)*(6*g + 2*rho/(3*g) - 4),
               "weighted gap")
    exact_zero(1 - R(3, 2)*m*(4-6*m) - (3*m-1)**2, "mean bound")
    Q = sp.Function("Q", positive=True)(x)
    w = sp.Function("w")(x)
    Y = Q**R(7, 4)*w
    Yss = Q*Y.diff(x, 2) + Q.diff(x)*Y.diff(x)/2
    potential = R(35, 2)*g - R(5, 2) - R(35, 16)*Q.diff(x)**2/Q
    residual = Q*w.diff(x, 2) + 4*Q.diff(x)*w.diff(x) + (28*g-6)*w
    exact_zero((Yss + potential*Y - Q**R(7, 4)*residual).subs(Q.diff(x, 2), 6*g-2),
               "Liouville equation")
    assert R(35, 2)*R(11, 36) - R(5, 2) - R(35, 16)/3 == R(305, 144) > 2
    # Upper estimates sqrt(24) < 5 and pi < 22/7 suffice.
    assert R(24, 81*9) + (10 + 2*R(22, 7))/9 < 2
    assert 9**4 == 6561
    print("PASS  angular gap, Liouville equation and finite-order constants")


def check_limits():
    m, delta, n, z = sp.symbols("m delta n z", positive=True)
    hom = 8*m**3*(1-m)**2*(1-2*m)
    ratio = (1-delta)**3*(1+delta/2)**2*(1+2*delta)
    exact_zero(hom.subs(m, (1-delta)/3)/K_STAR - ratio, "homogeneous ratio")
    exact_zero(ratio.series(delta, 0, 3).removeO() - 1 + R(15, 4)*delta**2,
               "quadratic deficit")
    U = 3*sp.log(R(1, 3) + x*z) + sp.log(R(4, 3) - 2*x*z)
    exact_zero(U.diff(x).subs(x, 0) - R(15, 2)*z, "weighted perturbation")
    d = 2/sp.sqrt(15)
    assert (R(10, 3)/d)**2 == R(125, 3)
    deficit = 1 - ratio.subs(delta, 10/(3*n*(n+7)+28))
    assert sp.limit(n**4*deficit, n, sp.oo) == R(125, 3)
    print("PASS  scaled perturbation and both leading deficits 125/3")


def check_recurrences():
    # Solve for I_ij / I_00 from the two relations following (10).
    lam = sp.Symbol("lambda")
    moments = {(0, 0): sp.S.One}
    for k in range(1, 6):
        row = sp.symbols(f"y0:{k+1}")
        eqs = [row[i] - row[k-i] for i in range(k+1)]
        eqs += [row[i] + row[i-1] - (lam-k*(k-1))*moments[i-1, k-i]
                for i in range(1, k+1)]
        if k % 2 == 0:
            j = k//2
            eqs.append((lam-j*(j-1))*row[j+1] + (lam/2+j**2)*row[j])
        solution, = sp.solve(eqs, row, dict=True)
        for i in range(k+1):
            moments[i, k-i] = sp.factor(solution[row[i]])
    T = (6*moments[3, 2]/(lam*(lam-2))
         - 24*moments[3, 1]/lam + 28*moments[3, 0])
    exact_zero(T + lam*(lam-6)*(13*lam-8), "cubic obstruction")
    print("PASS  general cubic factor -lambda*(lambda-6)*(13*lambda-8)")
    return lam, moments


def check_odd_orders():
    lam, moments = check_recurrences()
    fact = sp.factorial
    for degree in (4, 6, 8, 10, 12):
        value = sp.Integer(degree*(degree+1))
        p = sp.legendre(degree, x)
        d = [p.diff(x, i) for i in range(6)]
        cubic = integral(p**3)
        assert cubic == (2*fact(degree)**3/fact(3*degree+1)
                         * (fact(3*degree//2)/fact(degree//2)**3)**2) > 0
        for (i, j), formula in moments.items():
            measured = integral(A**(i+j)*d[i]*d[j]*d[i+j])
            assert measured == cubic*formula.subs(lam, value), (degree, i, j)
        assert d[3].subs(x, -1) == -value*(value-2)*(value-6)/48
        m = (value-6)/(3*value-8)
        a = m/d[3].subs(x, -1)
        z = sp.Symbol("z")
        dg = z + a*p
        dq = -3*z*A + 6*a*A**2*d[2]/(value*(value-2))
        exact_zero(dq.diff(x, 2) - 6*dg, "first variation of Q")
        proj = integral(A**3*d[3]*(dq*d[5] + 4*dq.diff(x)*d[4] + 28*dg*d[3]))
        norm = integral(A**3*d[3]**2)
        exact_zero(proj - (3*value-8)*z*norm + a*value*(value-6)*(13*value-8)*cubic,
                   "projected mode equation")
        mean_change, = sp.solve(proj, z)
        assert mean_change < 0
        if degree == 4:
            assert mean_change == -R(27, 241670)
    print("PASS  direct Legendre moments and negative mean changes for n = 1,3,5,7,9")


def check_order_zero():
    # Taylor coefficients along G'(0)=a*e, W(-1)=e for arbitrary real a.
    a, e, z = sp.symbols("a e z")
    m, b = R(3, 14), R(5, 14)
    g1 = a*x + x**3/28
    q1 = a*(x**3-x) + R(3, 280)*(x**5-x)
    v = 7*(x+1)*(420*a + 4*x**2 - 4*x + 7)/300
    exact_zero(q1.diff(x, 2) - 6*g1, "first radial jet")
    assert q1.subs(x, -1) == q1.subs(x, 1) == v.subs(x, -1) == 0
    exact_zero(b*(A*v.diff(x, 2) - 8*x*v.diff(x)) + 28*g1, "first mode jet")
    g2 = g1 + m*v
    for _ in range(3):
        g2 = sp.integrate(g2, x)
    g2 += z - (b*v.diff(x).subs(x, 0) + 3*q1.diff(x).subs(x, 0))*x**2/20
    proj = integral(A**3*(q1*v.diff(x, 2) + 4*q1.diff(x)*v.diff(x) + 28*g1*v + 28*g2))
    central, = sp.solve(proj, z)
    exact_zero(central + 7*a**2/45 + 7*a/13200 + R(631, 14414400), "second central jet")
    g2 = g2.subs(z, central)
    primitive = sp.integrate(sp.integrate(6*g2, x), x)
    q2 = (primitive - (1+x)*primitive.subs(x, 1)/2 - (1-x)*primitive.subs(x, -1)/2)
    G = m + e*g1 + e**2*g2
    Q = b*A + e*q1 + e**2*q2
    # Evaluate K at the left axis using P and P' from the reconstruction.
    g, gp, gpp = (G.diff(x, j).subs(x, -1) for j in range(3))
    r = Q.diff(x).subs(x, -1)
    p = r*gp + 2*g*(1-g)
    g_dp = g*(2*g*gp + 2*r*gpp) - r*gp**2
    K = sp.expand(p*r*g_dp - 2*g**2*p**2 + p**3)
    assert K.coeff(e, 1) == 0
    quadratic = 11160240*a**2 + 393120*a + 8221
    exact_zero(K.coeff(e, 2) + 3*quadratic/48941984, "angular constant Hessian")
    assert sp.discriminant(quadratic, a) < 0
    print("PASS  negative definite quadratic term of K at n = 0")


def primitive(f):
    return sp.Poly(f, x).integrate().as_expr()


def dirichlet(f):
    v = primitive(primitive(f))
    return sp.expand(v - (1+x)*v.subs(x, 1)/2 - (1-x)*v.subs(x, -1)/2)


def mode_change(g, q, w):
    return sp.expand(q*w.diff(x, 2) + 4*q.diff(x)*w.diff(x) + 28*g*w)


def even_quadratic(n):
    """Coefficient of t² along the tangent G1=a*x+Legendre(n+3,x)."""
    a, z, t = sp.symbols("a z t")
    lam = sp.Integer((n+3)*(n+4))
    m, b = (lam-6)/(3*lam-8), 10/(3*lam-8)
    leg = sp.legendre(n+3, x)
    w = sp.expand(leg.diff(x, 3)/m)
    g1 = a*x + leg
    q1 = dirichlet(6*g1)

    # The second-order correction to W is odd. On that subspace the
    # Jacobi operator is invertible and triangular in the monomials.
    residual = sp.expand(-mode_change(g1, q1, w)/b)
    v = sp.S.Zero
    for j in range(sp.degree(residual, x), 0, -2):
        diag = n*(n+7) - j*(j+7)
        term = (residual.coeff(x, j)/diag)*x**j
        v += term
        residual = sp.expand(residual - A*term.diff(x, 2) + 8*x*term.diff(x)
                             - n*(n+7)*term)
    assert residual == 0
    acc = -(b*v.diff(x).subs(x, 0) + 3*q1.diff(x).subs(x, 0)*w.subs(x, 0))/10
    g2 = z + acc*x**2/2 + primitive(primitive(primitive(g1*w + m*v)))
    q2 = dirichlet(6*g2)
    projection = integral(A**3*w*(mode_change(g1, q1, v) + mode_change(g2, q2, w)))
    slope = sp.expand(projection.diff(z))
    assert slope == (3*lam-8)*integral(A**3*w**2) and slope > 0
    central = -projection.subs(z, 0)/slope
    G = m+t*g1+t**2*g2.subs(z, central)
    Q = b*A+t*q1+t**2*q2.subs(z, central)
    g, gp, gpp = (G.diff(x, j).subs(x, -1) for j in range(3))
    r = Q.diff(x).subs(x, -1)
    p = r*gp + 2*g*(1-g)
    # Use the general inward-slope second-jet identity at the axis.
    K = sp.expand(2*g*p*(r**2*gpp + 2*(1-g)*(p-g)))
    assert K.coeff(t, 1) == 0
    quadratic = sp.Poly(K.coeff(t, 2), a, domain=sp.QQ)
    assert quadratic.degree() == 2 and quadratic.LC() < 0
    assert quadratic.discriminant() < 0
    if n == 2:
        exact_zero(quadratic.as_expr() + 480*(673321601*a**2-25638030*a+734697223)
                   /sp.Integer(486480187999), "second order example")


def check_even_orders():
    for n in range(0, 27, 2):
        even_quadratic(n)
    print("PASS  strict local maxima by exact discriminants at all even n from 0 through 26")


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run these checks")
    check_gap()
    check_limits()
    check_odd_orders()
    check_order_zero()
    check_even_orders()


if __name__ == "__main__":
    main()
