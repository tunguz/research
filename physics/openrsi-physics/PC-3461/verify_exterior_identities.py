"""Independent symbolic checks for EXTERIOR_COUNT.md (requires SymPy).
Run in PC-3461 with python3 -B verify_exterior_identities.py.
"""

from sympy import (
    Matrix,
    Rational as R,
    diff,
    exp,
    expand,
    eye,
    factor,
    simplify,
    sqrt,
    symbols,
    zeros,
)

import verify_exterior_count as cert

if not __debug__:
    raise RuntimeError("Do not disable assertions")


b, v, c, z, x = symbols("b v c z x")
state = Matrix([b, v, c, z])
rhs = Matrix(
    [
        b * (b - R(1, 2) + v),
        -v + R(2, 3) * v**2 - c * v / 2 - c**2 / 4 + c / 4 - 3 * b * c / 2 - z,
        -2 * z - b * c,
        z * (b - R(1, 2) + v + c) + b * c,
    ]
)


def dot(t):
    return factor(sum(diff(t, q) * r for q, r in zip(state, rhs)) + diff(t, x) * b * x)


def dx(t):
    return factor(dot(t) / (b * x))


def check_zero(*terms):
    for t in terms:
        assert factor(t) == 0, factor(t)


def check_system():
    a = 3 * b + v - R(1, 2)
    u = (a - 1) / 3 - c / 2
    G = (6 * b * b + 4 * b * v + rhs[1]) / (6 * b)
    Q = b * x * x
    L = 1 + z / b
    A = u * x
    B = (2 * u + c) * x
    check_zero(
        dot(G) - u * G,
        dot(L) - c * L,
        dx(Q) - a * x,
        dx(dx(Q)) - 6 * G + 2,
        dx(A) - 2 * G + 2 - L,
        dx(c * x) - 2 + 2 * L,
        B - 2 * (a - 1) * x / 3,
        a * x * (A + B) - A * A + A * B - B * B - Q * (6 * G + L - 4),
    )
    Y = dx(dx(G))
    W = factor(dx(Y) / G)
    check_zero(
        (b * x) ** 2 * Y / G - (c * c + 2 * c + 4 * z) / 6,
        36 * (b * x) ** 3 * W
        + b * (30 * c * c + 24 * c + 48 * z)
        + v * (10 * c * c + 20 * c + 16 * z)
        + 3 * c**3
        + 3 * c**2
        + 12 * c * z
        - 6 * c
        + 24 * z,
        dx(Q**3 * W) + 10 * Q**2 * Y,
        dx(Q**4 * dx(W)) - (6 - 28 * G) * Q**3 * W,
    )
    print("PASS reconstruction, energy, signs and Sturm equations")


def check_chart():
    M = rhs.jacobian(state).subs({b: 2, v: -R(3, 2), c: 2, z: -2})
    assert M == Matrix([[2, 2, 0, 0], [-3, -4, -3, -1], [-2, 0, -2, -2], [0, -2, 0, 2]])
    nu = (sqrt(5) - 1) / 2
    assert simplify((M - 2 * nu * eye(4)) * Matrix([-1, 1 - nu, 0, 1])) == zeros(4, 1)
    assert (M - 2 * eye(4)) * Matrix([1, 0, -2, 3]) == zeros(4, 1)
    q, e, w, m, n = symbols("q e w m n")
    total = (e + n) / (q - 2)
    C = (m - 2 * total) / (q + 2)
    B = (2 * w + (q + 4) * e - 6 * C - 2 * total) / (q * q + 2 * q - 4)
    V = ((q - 2) * B - e) / 2
    check_zero(*((q * eye(4) - M) * Matrix([B, V, C, total - B]) - Matrix([e, w, m, n])))
    assert expand(Matrix(cert.linear(state)) + Matrix(cert.quad(state, state)) - 12 * rhs) == zeros(
        4, 1
    )
    # Check the raw one-step recurrence against the symbolic time coefficients.
    # Integer division takes place only after computing both time polynomials.
    t, j = symbols("t j")
    S, deg = 6, 8
    a = tuple((3 * i - 5) * cert.D // 7 + 1 for i in range(4))
    d = tuple((i + 1) * cert.D // 17 - 1 for i in range(4))
    _, _, _, A, Bs = cert.trial(a, d, S, deg)
    X = sum((Matrix(row) * t**k for k, row in enumerate(A)), zeros(4, 1)) / cert.D
    U = sum((Matrix(row) * t**k for k, row in enumerate(Bs)), zeros(4, 1)) / cert.D
    F = rhs.xreplace(dict(zip(state, X + j * U))).applyfunc(expand)
    for i in range(4):
        for power, P in enumerate((A, Bs)):
            for k in range(deg):
                assert P[k + 1][i] == F[i].coeff(j, power).coeff(t, k) * cert.D // (S * (k + 1))
    print("PASS unstable chart, quadratic coefficients and sensitivity recurrence")


def check_transport():
    l, u, w, k, r = symbols("l u w k r")
    h = R(1, 2) - b
    f = Matrix([c, -b * (2 * (exp(l) - 1) + c)])
    J = f.jacobian([l, c])
    H = Matrix([[1, R(1, 4)], [R(1, 4), 1]])
    eq = J.subs({l: 0, b: R(1, 2)})
    assert eq.T * H + H * eq == -H / 2
    dt = r * (J * Matrix([u, w])) + r * r * k * f / h
    dom = r * f[0] * w + l * dt[1] - r * f[1] * u - c * dt[0]
    det = l * f[1] - c * f[0]
    check_zero(
        dom
        + r * b * (l * w - c * u)
        + 2 * r * b * (l * exp(l) - exp(l) + 1) * u
        - r * r * k * det / h
    )
    print("PASS rotation metric and determinant transport")


if __name__ == "__main__":
    check_system()
    check_chart()
    check_transport()
