"""Exact algebra for RATIO_THRESHOLDS.md. The uniform estimates are analytic."""

import sympy as s


def check_affine():
    b, t, x = s.symbols("b t x")
    m, a = (1-b)/3, b*t
    K = 8*m*(m**2-a**2)*(1-2*m)*((1-m)**2-a**2)
    Kstar = s.Rational(32, 729)
    expected = s.Rational(15, 4)*(1+3*t**2)
    assert s.expand(s.series(1-K/Kstar, b, 0, 3).removeO()-b*b*expected) == 0
    assert s.expand(s.series(-b*s.diff(K, b)/K, b, 0, 3).removeO()-2*b*b*expected) == 0
    Q = b*(1-x*x)*(1-t*x)
    assert s.expand(s.diff(Q, x, 2)-6*(m+a*x)+2) == 0
    assert s.expand(s.diff(Q, x).subs(x, -1)-2*b*(1+t)) == 0
    assert s.expand(s.diff(Q, x).subs(x, 1)+2*b*(1-t)) == 0
    print("PASS affine ratio, angular expansion and slope derivative")


def check_pencil():
    x, r = s.symbols("x r")
    Q, psi = s.Function("Q")(x), s.Function("psi")(x)
    X = Q*(1+r*psi)
    V = 10/(3*X)+s.Rational(8, 3)*s.diff(s.diff(X, x)/X, x)+2*(s.diff(X, x)/X)**2/3
    psiss = Q*s.diff(psi, x, 2)+s.diff(Q, x)*s.diff(psi, x)/2
    assert s.simplify(s.diff(V, r).subs(r, 0)+2*(5*psi-4*psiss)/(3*Q)) == 0
    y, sig = s.symbols("y sigma")
    A = 1-y*y
    j, f = s.Function("j")(y), s.Function("f")(y)
    d = s.diff(j, y)/j
    conjugate = sig/s.sqrt(j)*s.diff(A*j*s.diff(f/s.sqrt(j), y), y)
    expected = sig*(s.diff(A*s.diff(f, y), y) -
                    (s.diff(A*d, y)/2+A*d*d/4)*f)
    assert s.simplify(conjugate-expected) == 0
    print("PASS spectral variation and phase conjugation")


def check_mode():
    y, L = s.symbols("y L")
    A = 1-y*y
    # In y=-cos(theta), d_theta^2=A d_y^2-y d_y.
    def theta2(f):
        return A*s.diff(f, y, 2)-y*s.diff(f, y)

    p = s.Function("p")(y)
    for k in range(4):
        a = s.Rational(2*k+1, 4)
        residual = (-theta2(A**a*p)
                    + ((k*k-s.Rational(1, 4))/A-(L+s.Rational(1, 4)))*A**a*p)
        legendre = A*s.diff(p, y, 2)-2*(k+1)*y*s.diff(p, y)+(L-k*(k+1))*p
        assert s.simplify(residual/A**a+legendre) == 0

    # Compare the spectral integral and the independent cubic formula.
    def integral(f):
        return sum(c*2/(i+1) for (i,), c in s.Poly(f, y).terms() if i % 2 == 0)

    for l in range(3, 14):
        L = s.Integer(l*(l+1))
        b, m = 10/(3*L-8), (L-6)/(3*L-8)
        p = s.legendre(l, y)
        pp, ppp = s.diff(p, y, 2), s.diff(p, y, 3)
        assert s.expand(s.diff(A*A*pp, y)+(L-2)*A*s.diff(p, y)) == 0
        norm = integral(A**3*ppp**2)
        assert norm == 2*L*(L-2)*(L-6)/(2*l+1)
        # Remove the common sqrt(2l+1) from both answers.
        psi = 6*m*A*pp/(L*(L-2))
        spectral = -integral(A**3*ppp**2*(5*psi-4*b*theta2(psi)))/(5*norm)
        T = -L*(L-6)*(13*L-8)*integral(p**3)
        cubic = 3*m*T/((3*L-8)*norm)
        assert spectral == cubic
        assert spectral == 0 if l % 2 else spectral < 0
    print("PASS angular mode and independent homogeneous integrals for l=3 through 13")


def check_gain():
    A = 1300*s.sqrt(2)/(3*s.sqrt(3)*s.pi)
    H = 320/s.pi**2
    C = s.Rational(15, 4)
    assert s.simplify(3*A/(10*2*C)-A/25) == 0
    assert s.simplify(s.Rational(100, 9)*(2*C*A/25)**2/(2*H)) == s.Rational(21125, 108)
    l = s.symbols("l", positive=True)
    b = 10/(3*l*(l+1)-8)
    assert s.limit(l**5*(b**2-b.subs(l, l+1)**2), l, s.oo) == s.Rational(400, 9)
    print("PASS gain normalization and adjacent threshold spacing")


if __name__ == "__main__":
    check_affine()
    check_pencil()
    check_mode()
    check_gain()
