"""Algebra and illustrative profiles for the local Einstein collar calculation."""
from pathlib import Path
import sys

import numpy as np
import sympy as s

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import axes


def check(expr):
    assert s.cancel(expr) == 0, s.factor(expr)


def fg_trace():
    """Inward t expansion of A=gamma^-1 gamma'. The normal points outward."""
    E, H, lap, n2 = s.symbols('E H lap n2')  # H=tr S^2, n2=delta tr A at t^2
    L = s.diag(1, -1, -1, -1)/2
    ds = s.symbols('s0:3')
    # S and R are mixed tensors. Use diagonal data plus arbitrary products
    # S^i_j S^j_i for i<j. R enters the trace only through diagonal terms.
    S = s.diag(-E, ds[0], ds[1], E-ds[0]-ds[1])
    rv = s.symbols('r0:4')
    R = s.diag(*rv)
    off = s.Symbol('off')
    # A = L + t(-I/8 + 2S) + t^2(A_AdS,2 + B) + ...
    B = 3*R-2*L*S-S*L
    Aq = 2*S
    a1 = -s.eye(4)/8
    a2diff = (2*L*B + 2*a1*Aq + Aq**2).trace() + 4*off
    # A-A_AdS at order t^2 from trace and T,T Einstein rows.
    check(n2.subs(n2, E) + (L*Aq).trace()/2)
    eqs = [B.trace()-E, 2*B[0,0] - lap/2 - E - 2*S[0,0]]
    sol = s.solve(eqs, (rv[0], rv[3]), dict=True)[0]
    check(rv[0].subs(sol) - (lap/12-2*E/3))
    check((L*R).trace().subs(sol) - (lap/12-E/3))
    check(a2diff.subs(sol).subs(off, H-(S*S).trace())/6 - (lap/12-E/3+2*H/3))
    # Schwarzschild-AdS5 control in exact FG variables.
    t, M = s.symbols('t M')
    d = (1-t/4)**2 + M*t**2/4
    p = (1-(1+4*M)*t**2/16)**2/d
    det = p*d**3
    k = 4 - t*det.diff(t)/det
    diff = (k-k.subs(M,0)).series(t,0,5).removeO()
    check(diff + 3*M*t**3/4 - (M*M/2-M/4)*t**4)
    # Equal-spin Kerr-AdS control. X = t x, where x is squared radius
    # and F = t^3 B(x). The FG normalisation requires
    # X (X - t X')^2 = F. The tangential volume squared is proportional
    # to X F / t^4; d=Ma^2 so the Hopf momentum contributes -2 M d.
    d = s.symbols('d')
    X = 1 - t/2 + (1+4*(M-d))*t**2/16 - d*t**3/6 - d*t**4/16
    F = X**3 + t*X**2 + (d-M)*t**2*X + d*t**3
    trunc = lambda a: s.Poly(s.expand(a),t).rem(s.Poly(t**5,t)).as_expr()
    check(trunc(X*(X-t*X.diff(t))**2-F))
    vol = trunc(X*F)
    k = 4-t*vol.diff(t)/vol
    corr = (k-k.subs({M:0,d:0})).series(t,0,5).removeO()
    energy = (3*M+d)/4
    h = 4*energy**2/3 + 2*d**2/3 - 2*M*d
    check(corr+t**3*energy-t**4*(-energy/3+2*h/3))
    print('PASS  nonlinear FG trace coefficients and Schwarzschild / rotating Kerr-AdS controls')


def modes():
    x, psi, phi = coords = s.symbols('x psi phi')
    q = 1-x*x
    g = s.Matrix([[1/(4*q),0,0],[0,1,x/2],[0,x/2,s.Rational(1,4)]])
    gi = g.inv()
    eta = g[:,1]
    check(g.det() - s.Rational(1,16))
    # Gamma[k][i][j] for the round three-sphere
    I = range(3)
    G = [[[s.cancel(sum(gi[k,l]*(g[i,l].diff(coords[j]) +
                g[j,l].diff(coords[i])-g[i,j].diff(coords[l])) for l in I)/2)
                for j in I] for i in I] for k in I]
    def divfree(T):
        T = (gi*T).applyfunc(s.cancel)
        for j in I:
            check(sum(T[i,j].diff(coords[i])-sum(G[k][i][j]*T[i,k] for k in I) for i in I))
    def ip(U,V):
        return s.cancel((gi*U*gi*V).trace())
    def project(y):
        return s.integrate(s.cancel(y*s.legendre(4,x)), (x,-1,1))*9/2
    U = eta*eta.T - g/3
    divfree(U)
    check(ip(g,U))
    check(ip(U,U)-s.Rational(2,3))
    w,v = [s.Function(n)(x) for n in ('w','v')]
    j = w*eta + s.Matrix([0,0,v*q/4])
    check((j.T*gi*j)[0] - w*w - q*v*v/4)
    check((gi*j)[0])
    check((gi*j)[1] - w + x*v/2)
    check((gi*j)[2] - v)
    for ell in (2,4,6):
        Y = s.legendre(ell,x)
        L = 4*ell*(ell+1)
        hess = s.Matrix(3,3,lambda i,j:
            Y.diff(coords[i], coords[j])-G[0][i][j]*Y.diff(x))
        check(ip(g,hess)+L*Y)
        T = (hess + (L-2)*Y*g)/(2*L-6)
        D = Y*eta*eta.T - T
        divfree(T)
        divfree(D)
        check(ip(g,T)-Y)
        check(ip(g,D))
        check(ip(U,D)-Y*(L-4)/(2*L-6))
        if ell == 4:
            d4 = project(ip(D,D))
            c4 = project(ip(U,D))
            check(c4-s.Rational(38,77))
    # Odd transverse profiles at fixed constant Hopf momentum.
    check(project(-q*x**2/3)-s.Rational(8,105))
    check(project(-q*x**10/3)+s.Rational(8,2431))
    print('PASS  angular stress constraints, [U:D4]_4 =',c4,'[D4:D4]_4 =',d4)
    return float(d4),float(c4)


def example(tau, n, d4, c4):
    x, wt = np.polynomial.legendre.leggauss(n)
    h = axes.horizon(tau,x)
    p = np.sqrt(h["b"]*h["E"]*h["F"])*h["b"]*h["k"]/h["Gamma"]
    q = 1-x*x
    w = -p
    v = -4*p*(h['C']-x/2)/q
    np.testing.assert_allclose(x*w/2+q*v/4, -p*h['C'], atol=1.e-13)
    P4 = np.polynomial.legendre.legval(x,[0,0,0,0,1])
    j4 = 4.5*wt@(P4*(w*w+q*v*v/4))
    A0 = (2*j4-d4)/(2*c4)
    return np.array([-wt@w, -wt@(x*w/2+q*v/4), j4,A0])


def run():
    fg_trace()
    d4,c4 = modes()
    for tau in [-6,4]:
        data = example(tau,128,d4,c4)
        np.testing.assert_allclose(data, example(tau,80,d4,c4), atol=2.e-10,rtol=0)
        print('tau %+d  Jpsi %.9f  Jphi %.3g  j^2_4 %.8f  A0 %.8f'%(tau,*data))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
