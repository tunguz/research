"""Direct symbolic audit of the 5D Einstein equations in ingoing coordinates.

Run with Python 3 and SymPy. G = Gamma, c = C^2, L = Lambda, o = omega.
The calculation treats r, o and all unused x-jets as indeterminates.
"""
import sympy as s

G, U, V, Q, R, S, P, B, D, o, t, u, r, L, c = s.symbols(
    "G G1 G2 Q Q1 Q2 P P1 P2 o o1 o2 r L c")
W = s.Symbol('W')  # G''' / G
jets = {G: U, U: V, V: G*W, W: (10*L*V-3*R*W)/Q,
        Q: R, R: S, S: -6*L*U, P: B, B: D, o: t, t: u}
coords = ('v', 'r', 'x', 'phi1', 'phi2')
indices = range(5)


def partial(i, expr):
    if i == 1:
        return s.diff(expr, r)
    if i == 2:
        return sum(s.diff(expr, a)*b for a, b in jets.items())
    return s.S.Zero


# ds^2 = G (2 dv dr - c r^2 dv^2) + G/Q dx^2
#        + P (dphi1 + o dphi2 + r dv)^2 + Q/(G P) dphi2^2.
theta = s.Matrix([r, 0, 0, 1, o])
g = s.diag(-c*G*r**2, 0, G/Q, 0, Q/(G*P)) + P*theta*theta.T
g[0, 1] = g[1, 0] = G
inv = s.Matrix([
    [0, 1/G, 0, 0, 0],
    [1/G, c*r**2/G, 0, -r/G, 0],
    [0, 0, Q/G, 0, 0],
    [0, -r/G, 0, 1/P + o**2*G*P/Q, -o*G*P/Q],
    [0, 0, 0, -o*G*P/Q, G*P/Q],
])
if (g*inv).applyfunc(s.expand) != s.eye(5):
    raise ArithmeticError('Inverse metric mismatch')

dg = [g.applyfunc(lambda z: partial(i, z)) for i in indices]
conn = {}
for a in indices:
    for b in indices:
        for d in range(b+1):
            value = sum(inv[a, j]*(dg[b][j, d] + dg[d][j, b] - dg[j][b, d])
                        for j in indices)/2
            conn[a, b, d] = conn[a, d, b] = s.expand(value)
trace = [sum(conn[a, a, b] for a in indices) for b in indices]


def ricci(i, j):
    return sum(partial(a, conn[a, i, j]) + trace[a]*conn[a, i, j]
               - sum(conn[a, j, b]*conn[b, i, a] for b in indices)
               for a in indices) - partial(j, trace[i])


# Lucietti (arXiv:1808.02727), equations (4), (5), (7), (8), derivative of (9).
# No expansion in the perturbation parameter and no evaluation at r=0.
p_value = G*partial(2, Q*U/G) + 2*G*(c+L*G)
b_value = partial(2, p_value)
d_value = partial(2, b_value)
t_squared = (partial(2, Q*B/P)/G + 2*L + P/G**2)/P**2


def reduce_residual(expr):
    expr = s.expand(expr.xreplace({S: -2*c-6*L*G, u: -t*(U/G+2*B/P)}))
    expr = s.expand(expr.xreplace({t**2: t_squared}))
    # Clear monomial denominators before substituting P.
    numerator = s.together(expr).as_numer_denom()[0]
    expr = numerator.xreplace({P: p_value, B: b_value, D: d_value})
    return s.expand(expr.xreplace({S: -2*c-6*L*G}))


for i in indices:
    for j in range(i, 5):
        result = reduce_residual(ricci(i, j) - L*g[i, j])
        print(coords[i], coords[j], result)
        if result != 0:
            raise ArithmeticError('Nonzero Einstein residual')
print('PASS: all 15 independent components of Ric(g5) - Lambda g5 vanish.')
