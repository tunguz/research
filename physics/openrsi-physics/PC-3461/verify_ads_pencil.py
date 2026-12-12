"""Exact algebra used by ADS_PENCIL.md. Run with Python and SymPy."""

import sympy as sp


def check(label, expression):
    value = sp.cancel(expression)
    if value != 0:
        raise ArithmeticError(f"{label} failed: {sp.factor(value)}")


def flow_checks():
    x, Q, R, G, A, d, L, J = sp.symbols("x Q R G A d L J")
    coordinates = (x, Q, R, G, A, d, L, J)
    flow = (1, R, 6*G-2, G*A/Q, L+2*G-2, J+4*G-2,
            L*(d-2*A)/Q, J*(A-2*d)/Q)

    def derivative(f):
        return sp.cancel(sum(v*sp.diff(f, u) for v, u in zip(flow, coordinates)))

    def dot(f):
        return sp.cancel(Q*derivative(f))

    H = ((7*R+2*x)/3, (4*R+2*x)/3-A, (R+2*x)/3+A-d, (-2*R+2*x)/3+d)
    B = (6*Q*G, Q*L, Q*J, 0)
    for i in range(3):
        check("diagonal evolution", dot(H[i+1])-B[i]+B[i+1])
        check("off-diagonal evolution", dot(B[i])/B[i]-H[i]+H[i+1])

    lam = sp.Symbol("lam")
    U = [0, 0, 0, 1, 0]
    for i in [2, 1, 0]:
        U[i] = sp.expand((lam+H[i+1])*U[i+1]-B[i+1]*U[i+2])
        check("determinant derivative", dot(U[i])-B[i]*U[i+1])
        check("spectral equation", dot(dot(U[i]))-(lam+H[i])*dot(U[i])+B[i]*U[i])

    defect = R*(A+d)-A**2+A*d-d**2-Q*(6*G+L+J-4)
    W = derivative(derivative(derivative(G)))/G
    D = R**2+4*Q-6*Q*G
    shift = (R+2*x)/3
    det = U[0].subs(lam, -shift)
    check("cubic", U[0]-(lam+shift)**3+(lam+shift)*(D-defect)-det)
    check("cubic mode", det-2*Q*G*(R-2*A)+Q**3*W+(A-R)*defect)
    check("speed product", (6*G)**3*B[1]**2*B[2]-216*(G**3*L**2*J)*Q**3)

    # Elimination of the first derivative and its linearization.
    V = (16*G-2)/Q-2*(R/Q)**2
    check("mode potential", V-10/(3*Q)-sp.Rational(8, 3)*derivative(R/Q)-
          sp.Rational(2, 3)*(R/Q)**2)
    Wp = sp.Symbol("Wp")
    Ypp = 2*(R**2+Q*(6*G-2))*W + 4*R*Q*Wp + Q*((6-28*G)*W-4*R*Wp)
    check("mode reduction", Ypp+V*Q**2*W)
    f, g, h = sp.symbols("f g h")
    dQ, dR = -Q*f, -R*f-Q*g
    dG = -((6*G-2)*f+2*R*g+Q*h)/6
    dV = sum(z*sp.diff(V, v) for v, z in zip([Q, R, G], [dQ, dR, dG]))
    check("mode variation", dV-2*(5*f-4*(Q*h+R*g/2))/(3*Q))


def slope_checks():
    l, r, T = sp.symbols("l r T")
    m = (2*T-l-r)/(6*T)
    a = (l-r)/(2*T)
    left = [4*l/3, l/3, -2*l/3]
    right = [(2*T-4*r)/3, (2*T-r)/3, (2*T+2*r)/3]
    shifts = []
    for i in range(3):
        shifts += [x-y for x, y in zip(right[i:], reversed(left[i:]))]
    expected = [2*T*(m+a), 2*T*m, 2*T*(m-a), T*(1-m+a), T*(1-m-a), 2*T*(1-2*m)]
    for u, v in zip(shifts, expected):
        check("slope shift", u-v)
    check("slope product", sp.prod(shifts)-16*T**6*m*(m*m-a*a)*(1-2*m)*((1-m)**2-a*a))


if __name__ == "__main__":
    flow_checks()
    slope_checks()
    print("AdS pencil identities verified exactly")
