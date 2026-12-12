"""Exact identities used by SIMPLE_ENDS.md. Requires SymPy."""
from sympy import diff, symbols, cancel, integrate


def check(expr):
    assert cancel(expr) == 0, expr


x, G, L, R, Q, d = symbols("x G L R Q d")
t = (R - x) / 3
A = t - d
z = Q * (L - 1) + R * d + d**2
a = x + d
H = Q * (L - 1) + a * d
Z = 3 * (Q - t * a)
energy = R * (A + 2*t) - A**2 + 2*t*A - 4*t**2 - Q * (6*G + L - 4)


def dx(f):
    variables = (x, R, Q, d, L, G)
    values = (1, 6*G - 2, R, 1 - L, 2*d*L/Q, G*A/Q)
    return sum(diff(f, b) * v for b, v in zip(variables, values))


check(dx(dx(d)) + 2*L*d/Q)
check(dx(z) - 6*G*d)
check(H - z - (x - R) * d)
check((3*Q**2 / (2*G) * dx(dx(G)) - H).subs(
    G, G + energy/(6*Q)
))
check(6*Q*G - 3*Q - t*(2*R + x) + z + energy)
check(Q*dx(H) - Z*d + (x - R)*H)
check(Q*L - a*A - Z/3 - H)
check(6*Q*(G - 1) - 6*t*A + Z + H + energy)

c, k, y = symbols("c k y")
mu = (1 - k/c) / 2
check(k + (6*mu - 2)*c - (c - 2*k))
check(k*c - c**2 + 6*integrate((c - y)*2*mu*y/c, (y, 0, c)))
print("PASS  simple endpoints, geometric mode crossing and moment comparison")
