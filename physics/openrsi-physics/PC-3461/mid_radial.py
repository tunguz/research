"""Check the algebra in MID_RADIAL.md. Run with Python and SymPy."""

from sympy import (
    Rational, cos, cosh, diff, exp, expand, integrate, simplify,
    sin, sinh, sqrt, symbols,
)


def check(expression):
    result = simplify(expression)
    if result != 0:
        raise AssertionError(result)


def main():
    m, A, V, y, t = symbols("m A V y t", positive=True)
    g2 = 3*m - 1
    b = 3*m/(2 - m)
    L0, J0 = 2*(1 - m), 2*(1 - 2*m)
    G, L, J = m*exp(y - V/2), L0*exp(V/2 - 3*y), J0*exp(V/2 + 3*y)
    D = 6*G + L + J - 4
    F = -2 + 4*A + (6 - 6*A - b)*G + (-A + b/2)*L + (-A - b/2)*J
    check(F - (6*G - 2 - A*D - b*diff(D, y)/6))
    gap = 2*g2*exp(A*V + b*y) - F
    for expression in [gap, diff(gap, V) - m*(3 - b), diff(gap, y)]:
        check(expression.subs({V: 0, y: 0}))

    endpoint = F.subs(A, b/2)
    check(endpoint - (-2*(1 - b) + (6 - 4*b)*G - b*J))
    polynomial = 2*b*(1 - b) + (6 - 4*b)*m*(1 - b)*t - b*J0*(3 - b)*t**3
    check(polynomial.subs(t, 1))
    check(expand(diff(endpoint, y) - b*endpoint).subs(V, 0) - polynomial.subs(t, exp(y)))
    C, CL, CJ = 2 - 2*b/3, (1 - 2*b/3)*L0, (1 + b/3)*J0
    check(F.subs(A, 1 - b/6) - C + exp(V/2)*(CL*exp(-3*y) + CJ*exp(3*y)))
    check(C - CL - CJ - 2*g2)

    v, h = symbols("V_xi h_xi", real=True)
    sigma = A - Rational(1, 4) + b**2/12
    v_xi = v**2/4 + 3*h**2 - (A*v + b*h)*v
    check(v_xi + sigma*v**2 - 3*(h - b*v/6)**2)
    B, c, gamma = symbols("B c gamma", positive=True)
    integral = integrate((1 - gamma*t)*(1 - t/B), (t, 0, c))
    check(integral - c + (gamma + 1/B)*c**2/2 - gamma*c**3/(3*B))
    S = sqrt(B**2 + 1/gamma**2)
    rhs = -1/(2*S) - gamma**2*integrate(1 - t/S, (t, B, S))
    check(rhs + gamma*(sqrt(1 + gamma**2*B**2) - gamma*B))
    A0 = Rational(1, 4) - b**2/12
    alpha = m*(3 - b)/6
    check(alpha - m*(1 - m)/(2 - m))
    lam = alpha/g2
    B = A0 + lam
    sigma = 2*lam - A0
    check(4*B - 2 - (1 - b)*(5*b**2 + 6*b + 9)/(3*(5*b - 3)))
    check(sigma - 1 + b/2 - (1 - b)*(45 - 24*b - 5*b**2)/(12*(5*b - 3)))
    check(F.subs(A, A0) - F.subs(A, B) - lam*D)
    gap = 2*g2*exp(-sigma*V + b*y) - F.subs(A, B)
    for expression in [gap, diff(gap, V), diff(gap, y)]:
        check(expression.subs({V: 0, y: 0}))
    R, p, w = symbols("R p w")
    check(2*(R - A0*p/2 + b*w/2)*p - 3*(w + b*p/6)**2 - (2*R*p - p**2/4 - 3*w**2))
    check((3 - b)*(-V/2 + y)/4 + (1 - b)*(V/2 - 3*y)/4 - b*y/2 + V/4)
    potential = exp(-A0*V - b*y)*D
    check(diff(potential, V) + b*diff(potential, y)/6 + exp(-A0*V - b*y)*F.subs(A, A0))
    for S, C, sign in [(sin(t), cos(t), 1), (sinh(t), cosh(t), -1)]:
        f = sign*(1 - t*C/S)
        ft = -S*diff(f, t)
        check(-S*diff(ft, t) + C*ft - 2*f)
        check(-ft/f - (t - S*C)/(S - t*C))
    N, r = symbols("N r")
    rate = N + (r + 3)/2
    check(rate**2 - r*rate - 2 - (1 - r**2)/2 - 3*N - N**2 - (r**2 - 1)/4)
    print("MID_RADIAL: curvature, convexity and integral identities verified")


if __name__ == "__main__":
    main()
