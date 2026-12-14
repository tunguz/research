"""Independent symbolic check of the reduction to ODEs.

Written from scratch on 2026-12-14 as a review of the PC-3461 folder; it shares no code
with check_horizon.py or the other scripts in the repository.

Run:  python3 check_reduction.py      (needs sympy; about one second)

Claim under test: with
    gamma = (G/Q) dx^2 + P (dphi1 + w dphi2)^2 + Q/(G P) dphi2^2
    h     = -(G'/G) dx + (P/G)(dphi1 + w dphi2)
the near-horizon equation  Ric(gamma)_ab = 1/2 h_a h_b - nabla_(a h_b) + Lam gamma_ab
follows from the first-order flow
    G' = u G, P' = v P, Q' = R, R' = -2c - 6 Lam G, w' = k/(G P^2),
    (Q u)' = P/G - 2c - 2 Lam G,   (Q v)' = k^2/(G P^2) - P/G - 2 Lam G
together with the constraint E = 0.
Also: flow + E=0  =>  (Q^3 G'''/G)' = 10 Lam Q^2 G''.
Also: the scalar *(h ^ dh) = -k/G^3 (so G is an intrinsic invariant up to scale).
"""
import sympy as sp

x, p1, p2 = sp.symbols('x phi1 phi2')
c, Lam, k = sp.symbols('c Lambda k')
G, P, Q, R, u, v, w = [sp.Function(n)(x) for n in ['G', 'P', 'Q', 'R', 'u', 'v', 'w']]
X = [x, p1, p2]

g = sp.Matrix([[G/Q, 0, 0],
               [0, P, P*w],
               [0, P*w, P*w**2 + Q/(G*P)]])
ginv = g.inv()
h = sp.Matrix([-sp.diff(G, x)/G, P/G, P*w/G])

H1 = P/G - 2*c - 2*Lam*G
H2 = k**2/(G*P**2) - P/G - 2*Lam*G
flow = {
    sp.Derivative(G, x): u*G,
    sp.Derivative(P, x): v*P,
    sp.Derivative(Q, x): R,
    sp.Derivative(R, x): -2*c - 6*Lam*G,
    sp.Derivative(w, x): k/(G*P**2),
    sp.Derivative(u, x): (H1 - R*u)/Q,
    sp.Derivative(v, x): (H2 - R*v)/Q,
}


def red(e):
    """Reduce derivatives with the flow until none remain."""
    e = sp.sympify(e)
    for _ in range(12):
        e2 = e.doit().subs(flow)
        if not e2.has(sp.Derivative):
            return sp.simplify(e2)
        e = e2
    raise RuntimeError('did not reduce')


# Christoffels
def Gam(a, b, d):
    return sum(ginv[a, e]*(sp.diff(g[e, b], X[d]) + sp.diff(g[e, d], X[b]) - sp.diff(g[b, d], X[e]))
               for e in range(3))/2

Gm = [[[Gam(a, b, d) for d in range(3)] for b in range(3)] for a in range(3)]


def Ric(b, d):
    r = 0
    for a in range(3):
        r += sp.diff(Gm[a][b][d], X[a]) - sp.diff(Gm[a][b][a], X[d])
        for e in range(3):
            r += Gm[a][a][e]*Gm[e][b][d] - Gm[a][d][e]*Gm[e][b][a]
    return r


def nabla_h(a, b):
    return sp.diff(h[b], X[a]) - sum(Gm[e][a][b]*h[e] for e in range(3))

E = R*(2*u + v) - Q*(u**2 + u*v + v**2) - 2*H1 - H2
print('det gamma =', sp.simplify(g.det()))
ok = True
for a in range(3):
    for b in range(a, 3):
        res = Ric(a, b) - h[a]*h[b]/2 + (nabla_h(a, b) + nabla_h(b, a))/2 - Lam*g[a, b]
        res = red(res)
        if a == 0 and b == 0:
            ratio = sp.simplify(res/(E/(2*Q)))
            print('residual[x,x] / (E/(2Q)) =', ratio)
            ok &= (ratio.is_number)
        else:
            print(f'residual[{a},{b}] =', res)
            ok &= (res == 0)

# conservation of Q*E along the flow
print('(Q E)\' on flow =', red(sp.diff(Q*E, x)))

# fourth-order equation: (Q^3 G'''/G)' - 10 Lam Q^2 G''  modulo flow, as a multiple of E
G1 = red(sp.diff(G, x)); G2 = red(sp.diff(u*G, x)); G3 = red(sp.diff(G2, x))
lhs = red(sp.diff(Q**3*G3/G, x) - 10*Lam*Q**2*G2)
print('fourth-order eq residual on flow =', sp.factor(lhs))
print('  ... divided by E:', sp.simplify(lhs/E))

# Q'' equation
print("Q'' + 2c + 6 Lam G on flow =", red(sp.diff(Q, x, 2) + 2*c + 6*Lam*G))

# twist scalar *(h ^ dh) : epsilon^{abc} h_a d_b h_c / sqrt(det)
eps = sp.LeviCivita
tw = sum(eps(a, b, d)*h[a]*sp.diff(h[d], X[b]) for a in range(3) for b in range(3) for d in range(3))
print('*(h^dh) =', red(tw/sp.sqrt(sp.simplify(g.det()))))
print('ALL OK' if ok else 'MISMATCH')
