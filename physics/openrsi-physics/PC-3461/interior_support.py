"""Symbolic identities in INTERIOR_SUPPORT.md. Run with SymPy."""

import sympy as sy


if not __debug__:
    raise RuntimeError("Run without -O to check the identities.")


def zero(expr):
    value = sy.simplify(expr)
    assert value == 0, value


def action():
    Q, U, h, t, R, u, d = sy.symbols("Q U h t R u d")
    T = Q, U, h, t, R, u, d
    A, V, H, B, v, f = sy.symbols("A V H B v f")
    C, W, k, z, M, w, g = sy.symbols("C W k z M w g")
    phase = sy.Symbol("phase")
    ch = (A, V, H, phase, B, v, f)
    line = (C, W, k, z, M, w, g)

    def diff(expr, direction):
        return sum(y * expr.diff(x) for x, y in zip(T, direction))

    G = sy.exp(U / 2 + h)
    L = sy.exp(-U / 2 - 3 * h)
    J = sy.exp(t - U / 2 + 3 * h)
    density = R * u - Q * (u**2 / 4 + 3 * d**2) + 6 * G + L + J - 4
    cubic = diff(diff(diff(density, ch), line), line)
    target = (
        6 * G * (V / 2 + H) * (W / 2 + k)**2
        + L * (-V / 2 - 3 * H) * (-W / 2 - 3 * k)**2
        + J * (phase - V / 2 + 3 * H) * (z - W / 2 + 3 * k)**2
        - A * (w**2 / 2 + 6 * g**2)
        - 2 * C * (v * w / 2 + 6 * f * g)
    )
    zero(cubic - target)
    momentum = [density.diff(y) for y in (R, u, d)]
    linear = [diff(y, ch) for y in momentum]
    for value, expected in zip(linear, (v, B - (A * u + Q * v) / 2, -6 * (A*d + Q*f))):
        zero(value - expected)
    zero(G**2 * sy.exp(-2*h) - sy.exp(U))
    zero(L * J - sy.exp(t - U))
    zero(J / L - sy.exp(t + 6*h))
    print("PASS cubic action, boundary momenta and shooting coordinates")


def endpoints():
    a, b, s, q, m, n = sy.symbols("a b s q m n", positive=True)
    A = a / b
    Z = A * (2 * (1 / a + 1) / 3 + 2 * (b / a) / 3)
    B1, B2 = a * (s - q), 2 * ((1 + a) * q - a * s) / 3

    def partial(y):
        return y.diff(a) * a * s + y.diff(b) * b * q

    zero(b * partial(A) - B1)
    zero(-b * partial(Z) - B2)
    zero(sy.Matrix([B1, B2]).jacobian([s, q]).det() - 2 * a / 3)
    # The log term of U has zero first derivative in the cap angle.
    # In h, the acceleration coefficient is theta_vv/sqrt(3).
    r, y, e, theta2 = sy.symbols("r y e theta2")
    theta = theta2 * r**2 / 2
    Uterm = 2 * (1 - sy.cos(theta)) * sy.log(y)
    hterm = sy.sin(theta) * sy.log(y) / sy.sqrt(3)
    zero(Uterm.diff(r, 2).subs(r, 0))
    boundary = -6 * b * y * (-hterm.diff(y, r, r).subs(r, 0)) * e
    zero(boundary - 2 * sy.sqrt(3) * b * e * theta2)
    Uvv = -partial(A) * m + partial(Z) * n
    q_chi = sy.symbols("q_chi")
    zero(-b * q_chi * Uvv - q_chi * (B1 * m + B2 * n))
    print("PASS cap response, acceleration boundary and Hessian correction")


def support():
    a, c, s, q = sy.symbols("a c s q")
    B1, B2 = a * (s - q), 2 * ((1 + a) * q - a * s) / 3
    sol = sy.solve([B1 - 1, B2 - c], [s, q])
    zero(sol[s] - 1 - 3 * c / 2 - 1 / a)
    zero(sol[q] - 1 - 3 * c / 2)
    zero(B1.subs(s, q))
    zero(B2.subs(s, q) - 2 * q / 3)
    b, U, t = sy.symbols("b U t")
    yL = U - 2*t/3
    yR = (2*t/3 - a*yL)/b
    zero(B1*U + B2*t - a*s*yL - b*q*yR)
    for weight, factor in [(0, 1+1/a), (-1, 1-2/a)]:
        zero((sol[s] - factor * sol[q]).subs(c, weight))
    zero(sol[q].subs(c, -sy.Rational(2, 3)))
    # Center (0,-D), outward vertical at the origin.
    D, r, v, w, gamma, form = sy.symbols("D r v w gamma form")
    curve = sy.Matrix([r * v + w * r**2 / 2, D + form * r**2 / (2 * gamma)])
    zero(curve.dot(curve).diff(r, 2).subs(r, 0) / 2 - v**2 - D * form / gamma)
    print("PASS four directional tests and curvature identity")


def discriminant():
    A, B, C, D, X = sy.symbols("A B C D X")
    cubic = A * X**3 + 3 * B * X**2 + 3 * C * X + D
    reduced = -108*A*(C - B**2/A)**3 - 27*A**2*(D - 3*B*C/A + 2*B**3/A**2)**2
    zero(sy.discriminant(cubic, X) - reduced)
    p, q, r, s = sy.symbols("p q r s")
    u, v = p*X + q, r*X + s
    transformed = A * u**3 + 3 * B * u**2 * v + 3 * C * u * v**2 + D * v**3
    zero(sy.discriminant(transformed, X) - (p*s-r*q)**6 * reduced)
    print("PASS binary cubic discriminant and basis invariance")


def moments():
    F, H, z, K = sy.symbols("F H z K")
    G, P = sy.exp(F), sy.exp(H)
    L = P/G
    f = 6*G/L
    q = K/P**3
    a, b, c, d = sy.symbols("Fx Hx Fxx Fxxx")
    hp = -a*a - a*b - b*b - 2*c

    def xdiff(y):
        return a*y.diff(F) + b*y.diff(H) + c*y.diff(a) + hp*y.diff(b) + d*y.diff(c)

    def vdiff(y):
        return xdiff(y)/L

    S = G*P/(12*K) * (-c+a*b)
    zero(vdiff(vdiff(1/(12*G))) - q*S)
    zero(vdiff(vdiff(G*P**2/(6*K))) - f*S)
    zero(xdiff(S) + G*P/(12*K) * (d+3*a*c+a**3))
    zero(f**3*q - 216*K/L**6)
    zero((1/L)/(2*f) - 1/(12*G))
    zero((1/L)/(6*q) - G*P**2/(6*K))
    print("PASS common weight, length variation and monotonicity identity")


def jets():
    G, L, J, y = sy.symbols("G L J y")
    F1 = 2*G - 2 + L
    H1 = 2*G - L + J
    l1 = H1 - F1
    j1 = -F1 - 2*H1

    # Variation scaled to delta log G = 1 at fixed K, with delta log P = y.
    def derivative(expr):
        return G*expr.diff(G) + (y-1)*L*expr.diff(L) - (1+2*y)*J*expr.diff(J)

    zero(derivative((2*F1-H1)/L).subs(y, 2) - (4+6*J)/L)
    zero(derivative(-3*H1/L).subs(y, 0) + 12*G/L)

    R = 6*G-2
    F2 = (2*G*F1 + L*l1 - R*F1)/2
    H2 = (2*G*F1 - L*l1 + J*j1 - R*H1)/2
    l2 = H2 - F2
    j2 = -F2 - 2*H2
    F3 = (2*G*(F2+F1**2) + L*(l2+l1**2) - 3*R*F2 - 6*G*F1**2)/3
    H3 = (2*G*(F2+F1**2) - L*(l2+l1**2) + J*(j2+j1**2)
          - 3*R*H2 - 6*G*F1*H1)/3

    # For an exponential density, derivatives divided by the original density.
    def jet(t1, t2, t3):
        u = t1/L
        v = (t2-l1*t1)/L**2
        w = (t3-3*l1*t2+(2*l1**2-l2)*t1)/L**3
        return [sy.Integer(1), u, v+u**2, w+3*u*v+u**3]

    f = jet(2*F1-H1, 2*F2-H2, 2*F3-H3)
    q = jet(-3*H1, -3*H2, -3*H3)

    def varied(expr, rate):
        return derivative(expr).subs(y, sy.Rational(1, 2)) + rate*expr

    def Z(order):
        return sum(
            sy.binomial(order, i) *
            (q[i]*varied(f[order-2-i], sy.Rational(3, 2))
             + f[i]*varied(q[order-2-i], -sy.Rational(3, 2)))
            for i in range(order-1)
        )

    g0, l0, j0 = sy.Rational(1, 3), sy.Rational(4, 3), sy.Rational(2, 3)
    zero(Z(2))
    zero(Z(3) + 10*(3*G-1)/L)
    zero(Z(4).subs(G, g0) + 20*(3*L-4)/(3*L**2))
    zero(Z(5).subs({G: g0, L: l0}) + 45*(3*J-2)/16)
    zero(g0**3*l0**2*j0 - sy.Rational(32, 729))
    print("PASS density variations and nonvanishing test through fifth order")


if __name__ == "__main__":
    action()
    endpoints()
    support()
    discriminant()
    moments()
    jets()
