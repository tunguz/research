"""Derive the scalar equations from unrestricted biaxial horizon data.

All identities below are exact on an interior orbit chart, where G>0 and
A=det H>0. Coordinates are x, phi1, phi2, with constant volume density.
The original angular block is an arbitrary symmetric matrix. No spin,
affine profile or sign of c is imposed. Only the final sign argument
needs Lambda>0, as proved in lean/Positive.lean.inc.
"""
from functools import lru_cache

from sympy import Matrix, S, cancel, diag, diff, eye, factor, symbols


L = symbols("Lambda")


def check(label, expr):
    entries = list(expr) if isinstance(expr, Matrix) else [expr]
    for i, entry in enumerate(entries):
        residual = cancel(entry)
        if residual != 0:
            raise ArithmeticError(f"{label}, entry {i}: {factor(residual)}")


def derivative(rates):
    """Return the x derivative on the specified list of independent jets."""
    @lru_cache(None)
    def dx(expr):
        return cancel(sum(diff(expr, name)*rate for name, rate in rates.items()))

    return dx


def check_horizon():
    a, b, d, a1, b1, d1, a2, b2, d2 = symbols("a b d a1 b1 d1 a2 b2 d2")
    f, j, f1, j1, u, u1, G = symbols("f j f1 j1 u u1 G")
    dx = derivative({a: a1, b: b1, d: d1, a1: a2, b1: b2, d1: d2,
                     f: f1, j: j1, u: u1, G: G*u})
    H = Matrix([[a, b], [b, d]])
    A = H.det()
    Q = G*A
    beta = Matrix([f, j])
    h = Matrix([-u, f, j])
    metric = diag(1/A, H)
    inverse = metric.inv()
    indices = range(3)

    def partial(i, expr):
        return dx(expr) if i == 0 else S.Zero

    @lru_cache(None)
    def connection(i, m, n):
        return cancel(sum(
            inverse[i, t]*(partial(m, metric[n, t]) + partial(n, metric[m, t])
                           - partial(t, metric[m, n])) for t in indices
        )/2)

    def ricci(m, n):
        C = connection
        return cancel(sum(
            partial(i, C(i, m, n)) - partial(n, C(i, m, i))
            + sum(C(i, i, t)*C(t, m, n) - C(i, n, t)*C(t, m, i)
                  for t in indices) for i in indices
        ))

    def nabla(m, n):
        return partial(m, h[n]) - sum(connection(i, m, n)*h[i] for i in indices)

    # E=0 is precisely the intrinsic horizon equation.
    E = Matrix(3, 3, lambda m, n: cancel(
        ricci(m, n) - h[m]*h[n]/2 + (nabla(m, n) + nabla(n, m))/2 - L*metric[m, n]))
    B = H.inv()*H.applyfunc(dx)
    e = G*H.inv()*beta
    P = cancel((e.T*H*e)[0])
    check("metric volume", metric.det() - 1)
    check("mixed equation", e.applyfunc(dx) - 2*G*H.inv()*E[1:, 0])
    angular = (Q*B).applyfunc(dx) + 2*L*G*eye(2) + e*e.T*H/G
    check("angular equation", angular + 2*G*H.inv()*E[1:, 1:])
    trace = dx(G*dx(A)) + 4*L*G + P/G
    check("angular trace", angular.trace() - trace)
    check("log determinant derivative", B.trace() - dx(A)/A)
    radial = B.det() - 2*u1 - u**2 + (P/G**2 + 2*L)/A
    check("radial equation", radial - 2*E[0, 0] - trace/Q)
    check("one-form norm", (h.T*inverse*h)[0] - A*u**2 - P/G**2)
    check("one-form divergence", sum(inverse[m, n]*nabla(m, n)
                                    for m in indices for n in indices) + dx(A*u))
    print("PASS  intrinsic equations for a generic angular matrix and invariant one-form")


def check_matrix_step():
    # The mixed equation gives e'=0. Use the angular equation to compute
    # B'. Only rational identities are needed, even if det B vanishes.
    a, b, d, e1, e2 = symbols("a b d e1 e2")
    G, Q, Q1 = symbols("G Q Q1")
    H = Matrix([[a, b], [b, d]])
    e = Matrix([e1, e2])
    B = Matrix(2, 2, symbols("B11 B12 B21 B22"))
    B1 = -(Q1*B + 2*L*G*eye(2) + e*e.T*H/G)/Q
    P = (e.T*H*e)[0]
    P1 = (e.T*H*B*e)[0]
    P2 = (e.T*H*(B**2 + B1)*e)[0]
    det_derivative = (B.adjugate()*B1).trace()
    check("adjugate identity", 2*Q1*Q*B.det() + Q**2*det_derivative
          + Q*(2*L*G*B.trace() + (P*B.trace()-P1)/G))
    check("Cayley-Hamilton contraction", P2 - (B.trace()-Q1/Q)*P1
          + B.det()*P + (2*L*G + P/G)*P/Q)
    print("PASS  adjugate derivative and scalar P equation without dividing by P")


def check_scalar_step():
    G, G1, G2, G3, G4 = symbols("G G1 G2 G3 G4")
    Q, Q1, Q2, Q3, c = symbols("Q Q1 Q2 Q3 c")
    rates = {G: G1, G1: G2, G2: G3, G3: G4, Q: Q1, Q1: Q2, Q2: Q3}
    dx = derivative(rates)
    A, u = Q/G, G1/G
    P = -G*dx(G*dx(A)) - 4*L*G**2
    detB = 2*dx(u) + u**2 - (P/G**2 + 2*L)/A
    trB = dx(A)/A
    adj = dx(Q**2*detB) + Q*(2*L*G*trB + (P*trB-dx(P))/G)
    check("first integration", adj - 2*Q*(Q3 + 6*L*G1))
    P2 = (trB-Q1/Q)*dx(P) - detB*P - (2*L*G + P/G)*P/Q
    check("scalar contraction", G*P2 + G1*dx(P) + (2*G2-G1**2/G)*P)

    # On the connected interval Q''+6 Lambda G is constant, called -2c.
    q_second = -2*c - 6*L*G
    P = P.subs(Q2, q_second)
    dx = derivative({**rates, Q1: q_second})
    check("reconstructed P", P - G*dx(Q*u) - 2*G*(c+L*G))
    gaussian_F = (A*u**2 + P/G**2 + dx(A*u))/2 + L
    check("Gaussian null coefficient", gaussian_F - P/G**2 + c/G)
    residual = dx(Q**3*G3/G) - 10*L*Q**2*G2
    check("scalar equation", dx(G*dx(P)) + (2*G2-G1**2/G)*P - G**2/Q**2*residual)
    check("positive sign identity", dx(Q**3*G3*G2/G) - G2*residual
          - Q**3*G3**2/G - 10*L*Q**2*G2**2)
    print("PASS  signed c, Gaussian null coefficient, fourth-order reduction and sign identity")


def check_angular_reconstruction():
    # For e=(1,0) we have P>0 in the interior. The resulting first
    # integral extends through a zero of P by its polynomial expression.
    G, A, P, om, A1, P1, om1 = symbols("G A P omega A1 P1 omega1")
    dx = derivative({A: A1, P: P1, om: om1})
    H = Matrix([[P, P*om], [P*om, P*om**2 + A/P]])
    QB = G*A*H.inv()*H.applyfunc(dx)
    check("twist momentum", QB[1, 0] - G*P**2*om1)
    check("logarithmic slope", QB[0, 0] + om*QB[1, 0] - G*A*P1/P)
    Q, Q1, P2 = symbols("Q Q1 P2")
    dx = derivative({Q: Q1, P: P1, P1: P2})
    K = G*(P*Q1*P1 + P*Q*P2 - Q*P1**2) + 2*L*G**2*P**2 + P**3
    check("angular integral", G*P**2*(dx(Q*P1/P) + 2*L*G + P/G) - K)
    check("collapsing generator", K.subs({P: 0, Q: 0}))
    print("PASS  angular momentum, logarithmic slope and single-spin endpoint")


if __name__ == "__main__":
    check_horizon()
    check_matrix_step()
    check_scalar_step()
    check_angular_reconstruction()
