"""Exact algebra checks for WARP_CROSSING.md. Run with Python 3 and SymPy."""

import sympy as s


def jacobi():
    Q, R, F, H, G, L, J, beta, y, v, w, Dv, Dw, D2v, D2w, b = s.symbols(
        "Q R F H G L J beta y v w Dv Dw D2v D2w b"
    )
    energy = R * (F + H) - F**2 + F * H - H**2 - Q * (6 * G + L + J - 4)
    der = {
        Q: R,
        R: 6 * G - 2,
        G: G * F / Q,
        F: 2 * G - 2 + L,
        H: 4 * G - 2 + J,
        L: L * (H - 2 * F) / Q,
        J: J * (F - 2 * H) / Q,
        beta: 6 * G * y,
        y: (v - 3 * R * y - 5 * beta / 3) / Q,
        v: Dv,
        w: Dw,
        Dv: D2v,
        Dw: D2w,
    }

    def d(u):
        return s.factor(sum(u.diff(k) * vv for k, vv in der.items()))

    def D(u, t):
        return Q * d(d(u)) + (3 * R + t) * d(u)

    A = 2 * beta / 3 + H * y - v
    Z = beta / 3 + F * y + b * w - v
    e1 = D(A, H - F) - (4 - 20 * G) * A - 2 * Z + J * (A + beta)
    e2 = D(Z, F) - (10 - 20 * G - L) * Z + 2 * L * A
    C = Q**2 * d(d(G)) / G
    assert s.factor(Q * d(d(y)) + 4 * R * d(y) + (28 * G - 6) * y - Dv) == 0
    a = D(v, -F) + 2 * der[R] * v + 2 * b * w + C * der[y]
    c = (
        b * (D(w, F) + (3 * der[R] + der[F]) * w)
        - F * Dv
        - 2 * der[F] * v
        + 2 * C * der[y]
        + 3 * d(C) * y
    )
    assert s.factor(e1 + a + energy * der[y]) == 0
    assert s.factor(e2 + a - c) == 0
    print("Three Jacobi identities verified.")


def coercivity():
    D, E, V, S = s.symbols("D E V S")
    b = s.Rational(9, 25)
    Y = 2 * D / 3
    Z = 2 * D
    T = s.Rational(11, 10) * S + E
    main = (
        D**2 + E**2 + s.Rational(82, 25) * V**2 + s.Rational(123, 25) * S**2 - 2 * V * S
    )
    cost = (
        b * (V * D + S * E)
        + b * (2 * S * E + 2 * T * S)
        + S * D
        + 2 * E * V
        + 4 * T * V
        + b * V * Z
        + S * Z
        + 3 * E * Y
        + 6 * T * Y
    )
    A = s.hessian(main - cost / 5, [D, E, V, S]) / 2
    minors = [A[:k, :k].det() for k in range(1, 5)]
    assert all(m > 0 for m in minors)
    print("Leading minors:", minors)


if __name__ == "__main__":
    jacobi()
    coercivity()
