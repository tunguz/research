"""Rational supporting checks of SLOPE_INDEX.md. Run with SymPy."""

from sympy import (
    Matrix,
    Rational as R,
    diag,
    diff,
    expand,
    factor,
    integrate,
    legendre,
    ones,
    simplify,
    symbols,
)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def chain():
    Q, G, L, J = symbols("Q G L J", positive=True)
    r, F, H = symbols("R F H")
    C = Matrix([-4 * Q, 6 * Q * G, Q * L, Q * J])
    M = Matrix([[R(1, 2), 1, 0, 0], [1, R(4, 3), 1, 0], [0, 1, -2, 1], [0, 0, 1, -2]])
    slopes = Matrix([r, r + F, r + H - 2 * F, r + F - 2 * H])
    rhs = Matrix([6 * G - 2, 2 * G - 2 + L, 4 * G - 2 + J])
    assert (Q * slopes.jacobian([r, F, H]) * rhs - M * C).applyfunc(
        expand
    ) == Matrix.zeros(4, 1)
    z = symbols("z0:4")
    wdot = [
        sum(C[i] * M[i, j] * C[j] * (z[j] - z[i]) for j in range(4)) for i in range(4)
    ]
    assert expand(sum(wdot)) == 0
    for i in range(1, 4):
        assert expand(sum(wdot[i:]) - C[i - 1] * C[i] * (z[i - 1] - z[i])) == 0
    a, ax, axx, A = symbols("a ax axx A")
    # Row with p_0=4a and left signed density -4Q.
    w = -ax / C[1]
    left = diff(w, ax) * Q * axx + diff(w, Q) * Q * r + diff(w, G) * G * F
    right = -4 * a / C[0] - (4 * a - A) / C[1]
    Ta = -Q * axx + (r + F) * ax + (4 - 6 * G) * a
    assert simplify(C[1] * (left - right) - Ta + A) == 0
    print("PASS cumulative equations, symmetric tridiagonal matrix and scalar row")


def positive():
    Q, G, L, J, r, F, H = symbols("Q G L J r F H")
    s = (r + 5 * F) / 4
    sx = (6 * G - 2 + 5 * (2 * G - 2 + L)) / 4
    ratio = 4 - 6 * G - sx + (s * (2 * r + F) - s**2) / Q
    c = 1 - G + L / 4 + 3 * J / 2
    mat = Matrix([[7, 5, -12], [5, 19, -12], [-12, -12, 24]])
    v = Matrix([r, F, H])
    energy = r * (F + H) - F**2 + F * H - H**2 - Q * (6 * G + L + J - 4)
    assert expand(Q * (ratio - c) - v.dot(mat * v) / 16 - R(3, 2) * energy) == 0
    assert [mat[:i, :i].det() for i in range(1, 4)] == [7, 108, 288]
    print("PASS positive supersolution, energy identity and three leading minors")


def box():
    e = R(1, 60)
    fl, fh = R(3, 5) - e, R(3, 5) + e
    ql, qh = R(4, 5) - e, R(4, 5) + e
    rl, rh = R(1, 2) - e, R(1, 2) + e
    vl, vh = 6 / (3 + fh), 6 / (3 + fl)
    D = diag(1 / fh, 1 / qh) / rh
    N = vh * (ones(2) + diag(1 / fl, 1 / ql)) / rl**2
    assert (4 * D - N).det() < 0
    assert (10 * D - N).det() > 0 and (10 * D - N)[0, 0] > 0
    assert 4 / (rl * ql) < vl * (1 + 1 / qh) / rh**2
    print("PASS equal indices in the 1/60 box")


def corrected_box():
    e = R(1, 150)
    fl, fh = 1 - e, 1 + e
    ql, qh = R(2, 3) - e, R(2, 3) + e
    rl, rh = R(1, 4) - e, R(1, 4) + e
    vl, vh = 6 / (3 + fh), 6 / (3 + fl)
    D = diag(1 / fh, 1 / qh) / rh
    U = diag(1 / fl, 1 / ql) / rl
    N = vh * (ones(2) + diag(1 / fl, 1 / ql)) / rl**2
    M = vl * (ones(2) + diag(1 / fh, 1 / qh)) / rh**2 - diag(2 * vh / (fl * rl**2), 0)
    C = diag(R(9, 10) * vl / (fh * rh**2), 0)
    assert (4 * D - N)[0, 0] < 0 and (4 * D - N).det() > 0
    assert (4 * D - N + C).det() < 0 and (10 * D - N).det() < 0
    assert (18 * D - N)[0, 0] > 0 and (18 * D - N).det() > 0
    assert (10 * U - M).det() < 0
    assert 4 * R(1, 4) + 4 - 6 * R(1, 4) == R(7, 2)
    assert R(32, 729) * R(37, 60) ** 3 / (216 * R(47, 60)) < R(3, 14) ** 6
    print("PASS rank-one correction and exclusion above the scalar threshold")


def resonance():
    m, s, j = symbols("m s j")
    x = symbols("x", positive=True)
    d = x * (1 - x)
    P = x**j
    assert (
        simplify(
            -diff(diff(d**2 * P, x) / d, x)
            - 4 * P
            + 3 * diff(d, x) * diff(P, x)
            + d * diff(P, x, 2)
        )
        == 0
    )
    L, J = 2 - 2 * m, 2 - 4 * m
    f, q = 6 * m / L, J / L
    M = Matrix(
        [[s - L * (1 + f) + 4 * L / (s + 4 - 6 * m), -L * f], [-L * q, s - L * (1 + q)]]
    )
    assert (
        factor(M.det() - s * (s + 2 - 6 * m) * (s + 2 * m - 4) / (s + 4 - 6 * m)) == 0
    )
    b = 10 / (3 * (j + 2) * (j + 3) - 8)
    assert factor(b * (j + 1) * (j + 4) + 2 * (1 - b) / 3 - 4) == 0

    m = R(3, 14)
    Q = (1 - 3 * m) * d
    L, J = 2 - 2 * m, 2 - 4 * m
    g = legendre(3, 2 * x - 1)

    def twice(h):
        return integrate(integrate(h, (x, 0, x)), (x, 0, x))

    a = twice(6 * g)
    dl = diff(Q * diff(g, x) / m, x) - 2 * g
    dj = -J * (3 * g / m + 2 * dl / L)
    A = twice(L * 6 * g - 6 * m * dl)
    B = twice(L * dj - J * dl)
    for u in (a, A, B):
        assert (
            u.subs(x, 0)
            == u.subs(x, 1)
            == diff(u, x).subs(x, 0)
            == diff(u, x).subs(x, 1)
            == 0
        )
        assert u.subs(x, R(1, 4)) != 0
    assert (
        expand(-Q * diff(a, x, 2) + diff(Q, x) * diff(a, x) + (4 - 6 * m) * a - A) == 0
    )
    for y, k, z in ((A, 6 * m, 4 * a), (B, J, 0)):
        # Last two weak equations in volume x after inserting v=Lx.
        assert (
            simplify(
                diff(diff(y, x) / Q, x) + ((L + k) * y + k * (A + B - y) - L * z) / Q**2
            )
            == 0
        )
    print("PASS homogeneous spectrum and the shifted degree-three field")


if __name__ == "__main__":
    chain()
    positive()
    box()
    corrected_box()
    resonance()
