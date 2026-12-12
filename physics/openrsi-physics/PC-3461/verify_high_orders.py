"""Exact algebra checks for HIGH_ORDERS.md. The estimates are proved in the note."""

import sympy as s


def check_flux():
    G, L, J, Q, Qp, fp, up = s.symbols("G L J Q Qp fp up")
    jet = (G, L, J, Q, Qp, fp, up)
    rhs = (
        G*fp, L*(up-3*fp), J*(3*fp-2*up), Qp, 6*G-2,
        (-2+2*G+L-Qp*fp)/Q, -up**2+3*up*fp-3*fp**2,
    )
    error = Qp*up+Q*rhs[-1]-(6*G+L+J-4)
    diff = sum(v*s.diff(error, a) for a, v in zip(jet, rhs))
    assert s.cancel(diff+(2*up-3*fp)*error) == 0
    print("PASS flux closure")


def check_liouville():
    x = s.symbols("x")
    B, w = s.Function("B", positive=True)(x), s.Function("w")(x)
    y = B**s.Rational(7, 4)*w
    V = 35*(s.diff(B, x)**2/(16*B)-s.diff(B, x, 2)/12)
    H = -B*s.diff(w, x, 2)-4*s.diff(B, x)*s.diff(w, x)-s.Rational(14, 3)*s.diff(B, x, 2)*w
    yss = s.sqrt(B)*s.diff(s.sqrt(B)*s.diff(y, x), x)
    assert s.simplify((V*y-yss)/B**s.Rational(7, 4)-H) == 0
    A = 1-x*x
    assert s.cancel(V.subs(B, A).doit()-35*(x*x/(4*A)+s.Rational(1, 6))) == 0
    assert s.simplify(s.diff(s.sqrt(A), x, 2)+A**s.Rational(-3, 2)) == 0
    print("PASS Liouville potential and length kernel")


def seed(l):
    L = l*(l+1)
    b = s.Integer(10)/(3*L-8)
    m = (1-b)/3
    alpha, beta = 2*(1-m), 2*(1-2*m)
    return L, b, m, alpha, beta


def check_constants():
    l = s.symbols("l", positive=True)
    L, b, m, alpha, beta = seed(l)
    B = s.factor(3-4*m/alpha-4*m/beta)
    D = s.factor(m+9*alpha/2+(6*m-3*alpha)*L/(L-2))
    assert s.cancel(B-25*L/((L-1)*(L+4))) == 0
    assert s.cancel(D-(L-6)*(13*L-8)/((L-2)*(3*L-8))) == 0
    assert s.cancel(2*m-3*b*L+9*alpha-3*m*L-(6-L)) == 0
    assert s.cancel(b*L-3*alpha+2*m) == 0
    assert s.limit(s.cancel(-B*m/(8*b)-1-m**2/(1-m)**2), l, s.oo) == -s.Rational(25, 16)
    K = s.factor(m**3*alpha**2*beta)
    assert s.limit(s.cancel(l**5*(K.subs(l, l+1)/K-1)), l, s.oo) == s.Rational(500, 3)
    # Stirling prefactor after cancellation in the cubic Legendre moment.
    def pref(j):
        return s.sqrt(2*s.pi*j)
    I = pref(l)**3*pref(3*l/2)**2/((3*l+1)*pref(3*l)*pref(l/2)**6)
    d = s.limit(l**s.Rational(9, 2)*B*D/(L-6)*(2*l+1)**s.Rational(3, 2)*I, l, s.oo)
    assert s.simplify(d-1300*s.sqrt(2)/(3*s.sqrt(3)*s.pi)) == 0
    # Differentiated moment and the cubic mean term.
    Mlim = -2/s.pi*s.Rational(2, 5)*(6/s.pi*s.Rational(4, 3)-3*s.pi/4)
    Z = s.simplify(s.limit(L*B, l, s.oo)*Mlim-15)
    assert Z == -160/s.pi**2
    assert s.simplify(-d/(2*Z)) == 65*s.sqrt(6)*s.pi/144
    assert s.simplify(-d*d/(4*Z)) == s.Rational(21125, 108)
    print("PASS high-order coefficients, gap and maximizer")


def check_jet(l):
    """Independently solve (24),(27) in polynomials using P_l instead of eta."""
    x = s.symbols("x")
    L, b, m, alpha, beta = seed(l)
    p = s.legendre(l, x)

    def mean(v):
        return sum(a/(j+1) for (j,), a in s.Poly(v, x).terms() if j % 2 == 0)

    def primitive(v):
        w = s.Poly(v, x).integrate().integrate().as_expr()
        return s.expand(w-((1+x)*w.subs(x, 1)+(1-x)*w.subs(x, -1))/2)

    def H(g, f):
        return -s.diff(primitive(g)*s.diff(f, x), x).expand()

    w = mean(p*p)
    I = mean(p**3)
    if l % 2:
        assert I == 0
    else:
        f = s.factorial
        assert I == f(l)**3*f(3*l//2)**2/(f(3*l+1)*f(l//2)**6)
    C = (13*L-8)*I/((L-2)*(3*L-8)*w)
    Y = p+C
    Z = b*L/alpha*C
    T = Z-3*Y
    B = s.factor(3-4*m/alpha-4*m/beta)
    U = primitive(-3*s.diff(p, x)**2)
    source = alpha*U+m*Y**2+alpha*T**2/2+6*m*H(Y, Y)
    U = U-mean(source)/alpha
    source = source-mean(source)
    assert mean(p*source) == mean(x*source) == 0
    F = sum((2*j+1)*mean(source*s.legendre(j, x))*s.legendre(j, x)/(b*(L-j*(j+1)))
            for j in range(2, 2*l+1) if j != l)
    assert s.expand(b*(L*F+s.diff((1-x*x)*s.diff(F, x), x))-source) == 0
    U3pp = 3*s.diff(p, x)*(s.diff(U, x)-2*s.diff(F, x))

    def cubic(M):
        V = F+M
        W = U+b*L/alpha*M
        ordinary = 2*m*Y*V+m*Y**3/3+alpha*T*(W-3*V)+alpha*T**3/6
        return (alpha*mean(primitive(p)*U3pp)
                +mean(p*(ordinary+6*m*(H(Y, V)+H(V+Y**2/2, Y)))))

    base = cubic(0)
    assert cubic(1)-base == (6-L)*w
    M = base/((L-6)*w)
    k2 = B*M+(B-3)*mean(Y**2)/2-mean(T**2)-mean((3*Y-2*Z+B*C)**2)/2
    assert k2 < 0
    return k2/w


if __name__ == "__main__":
    check_flux()
    check_liouville()
    check_constants()
    for degree in (4, 5, 6):
        check_jet(degree)
    print("PASS direct Legendre jets at degrees 4, 5, 6")
