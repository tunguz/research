"""Exact identities for contact_integral.md. Requires SymPy."""

import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions")


def zero(expr):
    if s.simplify(s.expand(expr)) != 0:
        raise ArithmeticError(expr)


def coordinates():
    G, L, J, Q, q, f, p = s.symbols("G L J Q q f p", positive=True)
    # x-coordinate jet. q=Q_x, f=(log G)_x, p=U_x.
    rhs = {
        G: G * f,
        L: L * (p - 3 * f),
        J: J * (3 * f - 2 * p),
        Q: q,
        q: 6 * G - 2,
        f: (2 * G - 2 + L - q * f) / Q,
        p: -p * p + 3 * f * p - 3 * f * f,
    }

    def dt(expr):
        return L * sum(expr.diff(z) * F for z, F in rhs.items())

    E1, U1, R = L * f, L * p, Q / L
    zero(dt(U1) + 3 * E1**2)
    zero(
        dt(dt(R))
        - L * (6 * G + 2 * L - 4 - J)
        + L * (q * p - Q * (p * p - 3 * f * p + 3 * f * f) - (6 * G + L + J - 4))
    )
    zero(dt(R * E1) - L * (2 * G + L - 2))
    zero(dt(R) * U1 - 3 * R * E1**2 - L * (q * p - Q * (p * p - 3 * f * p + 3 * f * f)))

    g, P, b = s.symbols("g P b", positive=True)
    K = 4 * g * (1 - g) * P * (P - b)
    pi = P**2 / g**2 + 2 * P - 4 * (1 - g) * b / g
    zero((P / g) * (6 * g + P / g + K / (g * P**2) - 4) - pi)
    zero(pi.diff(P, 2) + pi.diff(P) / P - 4 / g**2 - 2 / P)
    zero(
        pi.diff(P, 2) / 6
        - pi.diff(P) ** 2 / (12 * pi)
        + (g**2 + 4 * (1 - g) * b / g) / (3 * g**2 * pi)
    )


def concomitant():
    U, E, K = s.symbols("U E K")
    L = s.exp(U - 3 * E)
    D = 6 * s.exp(E) * L - 4 * L + L**2 + K * s.exp(-U)
    R, R1, e, e1 = s.symbols("R R1 e e1")
    M, M1, l, l1, n, n1 = s.symbols("M M1 l l1 n n1")
    N, N1, Z, Z1, H, H1 = s.symbols("N N1 Z Z1 H H1")
    A, A1, B, B1, C, C1 = s.symbols("A A1 B B1 C C1")
    k1, k2 = s.symbols("k1 k2")

    # e=E', e1=E''. (A,B,C)=(X²R,X²U,X²E).
    def d(expr, z, y, k):
        return z * expr.diff(U) + y * expr.diff(E) + k * expr.diff(K)

    def d1(expr):
        return d(expr, Z, H, k1)

    def d2(expr):
        return d(expr, B, C, k2) + d1(d1(expr))

    rhs = {
        M: M1,
        M1: d(D.diff(U), l, n, 0),
        l: l1,
        l1: -6 * e * n1,
        n: n1,
        n1: (-d(D.diff(E), l, n, 0) / 6 - R1 * n1 - M1 * e - M * e1) / R,
        N: N1,
        N1: d1(D.diff(U)),
        Z: Z1,
        Z1: -6 * e * H1,
        H: H1,
        H1: (-d1(D.diff(E)) / 6 - R1 * H1 - N1 * e - N * e1) / R,
        A: A1,
        A1: d2(D.diff(U)),
        B: B1,
        B1: -6 * e * C1 - 6 * H1**2,
        C: C1,
        R: R1,
        e: e1,
    }
    h2 = rhs[H1]
    rhs[C1] = (
        -d2(D.diff(E)) / 6 - R1 * C1 - A1 * e - A * e1 - 2 * (N1 * H1 + N * h2)
    ) / R

    def dt(expr):
        return sum(expr.diff(z) * F for z, F in rhs.items())

    def omega(N, N1, Z, Z1, H, H1):
        return (
            M * Z1
            - M1 * Z
            + l * N1
            - l1 * N
            - 6 * (n * (R * H1 + N * e) - H * (R * n1 + M * e))
        )

    zero(dt(omega(N, N1, Z, Z1, H, H1)) + k1 * s.exp(-U) * l)
    cubic = (
        6 * s.exp(E) * L * (l - 2 * n) * (Z - 2 * H) ** 2
        + (8 * L**2 - 4 * L) * (l - 3 * n) * (Z - 3 * H) ** 2
        - K * s.exp(-U) * l * Z**2
    )
    zero(
        dt(omega(A, A1, B, B1, C, C1))
        + 6 * M * H1**2
        - cubic
        - (2 * k1 * Z - k2) * s.exp(-U) * l
        - 12 * n * dt(N * H1)
    )


def jet_extension():
    t, s0, pi = s.symbols("t s0 pi")
    R, U, E, R1, U1, E1 = s.symbols("R U E R1 U1 E1")
    # Infinitesimal rescaling with K fixed.
    N, Z, H = -2 * R + t * R1, t * U1, t * E1
    zero(N.subs({t: 0, R: 0}))
    zero((N.diff(t) + R1 * N.diff(R)).subs({t: 0, R1: 1}) + 1)
    zero(Z.diff(t).subs(U1, pi) - pi)
    zero(H.subs(t, 0))

    # Coordinates k,c at the critical point. Z_k=eta Z_c, Z_c=(g_c,S_c).
    gc, Sc, eta, q = s.symbols("gc Sc eta q", positive=True)
    base = s.Matrix([[eta * gc, gc], [eta * Sc, Sc], [1, 0]])
    normal = base[:, 0].cross(base[:, 1])
    assert normal == s.Matrix([-Sc, gc, 0])
    change = s.Matrix([[1, 0], [-eta, 1 / s.sqrt(q)]])
    assert base * change == s.Matrix([[0, gc/s.sqrt(q)], [0, Sc/s.sqrt(q)], [1, 0]])
    wkk, wkc, wcc = s.symbols("wkk wkc wcc")
    omega = s.Matrix([[wkk, wkc], [wkc, wcc]])
    Jk, Jc = -wkk + eta*wkc, -wkc + eta*wcc
    parabolic = Jc**2 + wcc * (Jk - eta*Jc)
    b = -s0 / s.sqrt(q) * (change.T * omega * change)
    zero(b.det() + s0**2 / q**2 * parabolic)


if __name__ == "__main__":
    coordinates()
    concomitant()
    jet_extension()
    print("Canonical equations, concomitants and curvature test checked.")
