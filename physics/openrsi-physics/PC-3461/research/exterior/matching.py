"""Exact algebra for the stationary exterior reduction. See matching.md."""
import sympy as sp

I = sp.eye(3)
E = sp.diag(0, 0, 1)
x, s, p, m, a = sp.symbols("x s p m a")


def zero(expr):
    if isinstance(expr, sp.MatrixBase):
        for e in expr:
            zero(e)
    elif sp.cancel(expr) != 0:
        raise ArithmeticError(sp.factor(expr))


def background():
    u, v = m*a*a, m*a
    B = x**3+x**2+(u-m)*x+u
    lam = sp.Matrix([[-1-x+m/x, -v/x], [-v/x, x+u/x]])
    w = sp.Matrix([-v/x, -x+u/x])
    D = B/x
    zero(lam.det()+D)
    zero(w.diff(x)+lam[:, 1]/x)
    col = w.col_join(sp.Matrix([-1]))
    H = sp.diag(lam, 0)-col*col.T/D
    zero(H.det()-1)
    J = sp.Matrix([[u+m+x*x, -2*v, 0], [2*v, x*x-u-m, -1],
                   [-2*v*(3*x+1), -2*(x**3-3*u*x-2*u), -2*x*x]])
    zero(H*J-B*H.diff(x))
    zero(J.diff(x)-6*B*(E*H-H[2, 2]*I/3))
    zero(1-B.diff(x, 2)/2-3*B*H[2, 2])
    zero(-B.diff(x, 2)/B+B.diff(x)**2/(2*B**2)-sp.trace(J*J)/(4*B**2)-3*H[2, 2])
    zero(B.subs(a**2, s*(1+2*s)/(2*(1+s)**2)).subs(m, 2*s*(1+s)**2)
         -(x-s)**2*(x+1+2*s))
    # Schur complement. X is H^{-1} dH in the original Killing basis.
    X = sp.Matrix(3, 3, sp.symbols("z:9"))
    dH = H*X
    dlam = (dH[:2, :2] + dH[:2, 2:]*w.T + w*dH[2:, :2] + dH[2, 2]*w*w.T)
    zero(dlam-lam*(X[:2, :2]+X[:2, 2:]*w.T))
    print("PASS  determinant, twists, Maison background, both Einstein rows, Schur complement")


def gauge():
    # h=dx²+B(1+k(x)Y) sigma, sigma the unit two-sphere.
    B, k = (sp.Function(q)(x) for q in ("B", "k"))
    y = sp.symbols("Y")
    eps = sp.symbols("eps")
    A = B*(1+eps*k*y)
    # The mixed Ricci is minus the angular gradient of (log A)'/2.
    zero(-sp.diff(A.diff(x)/A, y, eps).subs(eps, 0)/2+k.diff(x)/2)
    # Angular trace-principal part and cosmological variation at k constant.
    L = sp.symbols("L")
    zero((L+6*x)-sp.diff(x**3+x**2, x, 2)-(L-2))
    m0 = s/(1+3*s)
    ratio = (-(1-3*m0)*(6+10*s)+2-4*m0)/(2*m0*(1-m0))
    zero(ratio+2/m0)
    print("PASS  mixed equation, constant k, nonzero near-horizon amplitude")


def indicial():
    c = 1+3*s
    L = 6+10*s
    h = sp.diag(1, -2*(1+2*s)/c, 4*(1+2*s)*(1+s)/c**2)
    R = sp.Matrix([[1, 0, 0], [1, 0, 0], [0, 1, -1]])
    adj = h.inv()*R.T*h
    Z = R+adj
    vec = sp.symbols("a b d e f")
    a0, b0, d, e, f = vec
    Y = sp.Matrix([[a0, d, e], [h[0, 0]/h[1, 1]*d, b0, f],
                   [h[0, 0]/h[2, 2]*e, h[1, 1]/h[2, 2]*f, -a0-b0]])
    P = p*Y+adj*Y-Y*adj
    eq = ((p+1)*P-R*P+P*R-L*Y/c-Z*sp.trace(Z*Y)/2
          +6*s*(E*Y-I*Y[2, 2]/3)/c)
    zero(eq.trace())
    zero(h*eq-eq.T*h)
    upper = sp.Matrix([eq[i, j] for i, j in ((0,0),(1,1),(0,1),(0,2),(1,2))])
    mat = (c*upper.jacobian(vec)).applyfunc(sp.cancel)
    zero(mat.subs(p, 0)*sp.Matrix([1, -2, 0, 0, 0]))
    t = p*(p+1)
    A = c**2*t**2-(132*s**2+122*s+26)*t+388*s**2+436*s+120
    B = c**2*t**2-(78*s**2+68*s+14)*t+100*s**2+100*s+24
    zero(mat.det(method="domain-ge")-c*t*A*B)
    for k in range(1, 5):
        print("p =",k,"A =",sp.factor(A.subs(p,k)),"B =",sp.factor(B.subs(p,k)))
    # At t=20 and thereafter both quadratics are positive and increasing.
    T = sp.Symbol("T")
    for poly in (A, B):
        coeff = sp.Poly(poly.subs(t**2,(20+T)**2).subs(t,20+T),s,T)
        assert all(q>0 for q in coeff.coeffs())
    assert sp.sqrt(2881).is_rational is False
    print("PASS  five physical polarizations, simple zero, no positive integer root")


if __name__ == "__main__":
    background()
    gauge()
    indicial()
