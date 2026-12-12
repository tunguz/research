"""Exact algebra for NEAR_EXTREMAL_LIMIT.md, NEAR_EXTREMAL.md and EXTREMAL_SLOPES.md.

The uniform estimates, gluing and compactness arguments are analytic.
"""

import sympy as s


def check_scaling():
    d, k, u, f = s.symbols("d k u f")
    m = (1+d**2*k**2)/3
    alpha, beta = 2*(1-m), 2*(1-2*m)
    K = m**3 * alpha**2 * beta
    assert s.series(K/s.Rational(32, 729), d, 0, 6).removeO() == 1-15*d**4*k**4/4

    Omega2, c = s.Rational(10, 3), s.Rational(2, 5)
    G = m*s.exp(d**2*f)
    L = alpha*s.exp(d**2*(u-3*f))
    J = beta*s.exp(d**2*(3*f-2*u))
    H, D = -2+2*G+L, 6*G+L+J-4
    assert s.expand(s.series(H, d, 0, 4).removeO()+d**2*Omega2*(f-c*u)) == 0
    assert s.expand(s.series(D, d, 0, 6).removeO() -
                    d**4*(2*k**2*u+10*(f-c*u)**2+c*u**2)) == 0
    cm = 6*m/(6-8*m)
    assert s.cancel(s.diff(6*G+cm*H, f).subs({u: 0, f: 0})) == 0

    R, V, P, r, v, p = s.symbols("R V P r v p")
    sub = {r: d*R, v: d**2*V, p: d**3*P}
    Z = p**2-3*p*v+3*v**2
    Zs = d**2*P**2-3*d*P*V+3*V**2
    assert s.expand((r*p-Z-D).subs(sub)/d**4-(R*P-Zs-D/d**4)) == 0
    assert s.expand((r*p/2-Z).subs(sub)/d**4-(R*P/2-Zs)) == 0
    assert s.expand((6*G-2-r*r/2).subs(sub)/d**2 -
                    (2*k*k-R*R/2+6*(G-m)/d**2)) == 0
    assert s.expand((H-r*v/2+v**2-r*v/2).subs(sub)/d**2 -
                    (H/d**2-d*R*V+d*d*V**2)) == 0
    print("PASS small-scale energy, linear cancellation and homogeneous deficit")


def check_oscillator():
    t, d, omega, N = s.symbols("t d Omega N")
    q, f, u = (s.Function(v)(t) for v in ("q", "f", "u"))
    c = s.Rational(2, 5)
    k = s.diff(q, t)/(2*q)
    Y = s.sqrt(q)*(f-c*u)
    f2 = -2*k*s.diff(f, t)-omega**2*(f-c*u)/d**2+N
    left = s.diff(Y, t, 2).subs(s.diff(f, t, 2), f2)+omega**2*Y/d**2
    right = (s.diff(k, t)+k**2)*Y+s.sqrt(q)*(N-c*(s.diff(u, t, 2)+2*k*s.diff(u, t)))
    assert s.simplify(left-right) == 0
    y = s.Function("y")(t)
    y1 = s.sqrt(t/2)*y
    assert s.simplify(s.diff(y1, t, 2)+(omega**2+1/(4*t*t))*y1 -
                      s.sqrt(t/2)*(s.diff(y, t, 2)+s.diff(y, t)/t+omega**2*y)) == 0
    # Inner volume x=t^2/4, regular solution through the second jet.
    x = s.symbols("x")
    yx = 1-omega**2*x+omega**4*x*x/4
    assert s.expand(s.diff(x*s.diff(yx, x), x)+omega**2*yx-omega**6*x*x/4) == 0
    assert s.diff(yx, x, 2) == omega**4/2

    a, theta = s.symbols("a theta")
    assert s.trigsimp(10*(a*s.cos(theta))**2 +
                      3*s.Rational(10, 3)*(a*s.sin(theta))**2 - 10*a**2) == 0
    print("PASS rotating pair, inner regular mode and averaged energy")


def check_pulse():
    u, h = s.symbols("u h")
    H = u*s.sqrt(1+2*u/15)
    assert s.simplify(s.diff(H, u)-(1+u/5)/s.sqrt(1+2*u/15)) == 0
    assert s.simplify(H*s.diff(H, u)-u-u*u/5) == 0
    # h=tanh(t/2)
    def dt(expr):
        return s.expand((1-h*h)*s.diff(expr, h)/2)

    pulse = -s.Rational(15, 2)*(1-h*h)
    q = h*(1-h*h)
    assert q.subs(h, 0) == 0 and dt(q).subs(h, 0) == s.Rational(1, 2)
    assert s.expand(dt(pulse)-15*q/2) == 0
    assert s.expand(dt(dt(pulse))-pulse-pulse**2/5) == 0
    assert s.expand(dt(dt(q))-(1+2*pulse/5)*q) == 0
    assert s.expand(dt(dt(dt(q)))-(1+2*pulse/5)*dt(q)-3*q**2) == 0
    # Y q' - Y' q = 1/2; q ~ 4 exp(-t), Y ~ a exp(t).
    a = s.symbols("a")
    assert s.solve(-4*a-4*a-s.Rational(1, 2), a) == [-s.Rational(1, 16)]
    assert (4*(-s.Rational(1, 16))-(-4)*(-s.Rational(1, 16)))/3 == -s.Rational(1, 6)

    # Scaled double-zero orbit, X=gamma^2 x=h^2
    X, d = s.symbols("X gamma")
    m = (1+d*d)/3
    G, Q = (1-2*d**2)/3+d*d*X, X*(1-X)**2/d**2
    L = 2-2*G+d**2*s.diff(Q*d**4/G, X)
    ratio = s.cancel(G**3*L/(2*m**3*(1-m)))
    assert s.expand(s.series(ratio, d, 0, 4).removeO().subs(X, h*h) -
                    (1+d*d*pulse)) == 0
    assert s.expand(dt(h*h)-q) == 0
    print("PASS limiting scalar equation, terminal transversality and affine pulse")


def check_matrices():
    R, P, f, u, V = s.symbols("R P f u V")
    H = f-2*u/5
    coordinates = s.Matrix([-10*H/3, -10*V/3, 3*V**2+10*H**2+2*u+2*u*u/5-R*P])
    base = {f: 0, u: 0, V: 0}
    assert coordinates.jacobian([f, V, u]).subs(base).det() == s.Rational(200, 9)

    g, w = s.symbols("gamma omega")
    m = (1+g*g)/3
    w2 = (25-35*m)/4
    M = s.Matrix([[2, 1/g], [-10*m/g, -3]])
    A = M+s.eye(2)/2
    assert (A**2+w2/g**2*s.eye(2)).applyfunc(s.expand) == s.zeros(2)
    S = s.Matrix.hstack(s.eye(2)[:, 0], -(g/w)*A[:, 0])
    J = s.Matrix([[0, 1], [-1, 0]])
    assert (w*(A*S-(w/g)*S*J)).applyfunc(
        lambda z: s.expand(z).subs(w**2, w2).expand()) == s.zeros(2)
    assert s.cancel(S.det()-10*m/w) == 0
    print("PASS scaled coordinates and rapid rotation conjugacy")


def check_slope_offset():
    b, theta, x, y = s.symbols("b theta x y")
    v0 = 15*b*(1-b*b)/2
    c = 30*(1-b)/(1+b)
    offset = s.cancel(v0/(16*c))
    assert s.cancel(offset-b*(1+b)**2/64) == 0
    assert offset.subs(b, 1) == s.Rational(1, 16)
    # C0*nu^2=v0 on the oval.
    d2 = 2*s.diff(s.log(offset), b)/s.diff(v0, b)
    assert d2.subs(b, 1) == -s.Rational(4, 15)

    R = s.Matrix([[s.cos(theta), s.sin(theta)], [-s.sin(theta), s.cos(theta)]])
    M = s.diag(1, -s.Rational(3, 2))
    avg = lambda v: s.integrate(v, (theta, 0, 2*s.pi))/(2*s.pi)
    assert (R.T*M*R).applyfunc(avg) == -s.eye(2)/4
    vec = R*s.Matrix([x, y])
    assert s.expand(avg(vec[1]**2)-(x*x+y*y)/2) == 0
    print("PASS derivative at the limiting slope maximum and rotation averages")


if __name__ == "__main__":
    check_scaling()
    check_oscillator()
    check_pulse()
    check_matrices()
    check_slope_offset()
