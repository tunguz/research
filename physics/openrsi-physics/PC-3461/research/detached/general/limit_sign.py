"""Local algebra for limit_sign.md. No asymptotic or ODE bounds are computed."""

from sympy import (
    Matrix,
    Rational as Q,
    diff,
    factor,
    log,
    simplify,
    symbols,
)

if not __debug__:
    raise RuntimeError("Enable assertions.")


def coordinates():
    a, b, c, m = symbols("a b c m", real=True)
    T = log(2) + a + b + c
    J, L = log(2) + c - b, b - a
    X, H = -J - L, (J - L) / 6
    Y, Z = X + T / 2, H - X / 6
    assert simplify(Y - (3 * a - J) / 2) == 0
    assert simplify(Z - J / 3) == 0
    assert simplify(H + b / 2 - T / 6) == 0
    A = Matrix([X, H, T]).jacobian([a, b, c])
    assert A.det() != 0
    K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    gd, pd = 1 - 2 * m, (1 - m) ** 2
    Xd = log((1 - 2 * m) / (8 * m**3))
    assert factor(gd**2 * pd / K - (1 - 2 * m) / (8 * m**3)) == 0
    alpha = factor(diff(Xd, m) / diff(log(K), m))
    assert factor(alpha - (1 - m) / (3 * m - 1)) == 0
    assert factor((alpha + 1) / (2 * alpha + 1) - 2 * m / (1 + m)) == 0
    ja = factor(K / (m * (2 * m * (1 - m)) ** 2))
    assert factor(ja / (6 * m - 2 + 2 * ja) - (1 - 2 * m) / (1 - m)) == 0
    h, beta = symbols("h beta")
    # Leading determinants times K. beta is the signed derivative of B.
    vec = A * Matrix([a, b, c])
    det = Matrix.hstack(Matrix([alpha, h, 1]), Matrix([0, beta, 0]), vec).det()
    assert factor(det - beta * (alpha * (a + b + c) - a + c)) == 0
    assert A * Matrix([1, -2, 1]) == Matrix([0, 1, 0])
    print("PASS ray coordinates, transformed determinant and response ratio")


def central():
    # Conformal identification of a clockwise mode derivative on the section.
    G, q, r = symbols("G q r", positive=True)
    transform = q ** Q(1, 2) * Matrix([[0, 1], [-10 * G, -5 * r / 4]])
    assert factor(transform.det() - 10 * G * q) == 0
    u, a, b = symbols("u a b", positive=True)
    y, v = a * u ** Q(7, 2), b * u ** Q(-5, 2)
    assert simplify(-y * diff(v, u) + v * diff(y, u) - 6 * a * b) == 0
    C, c1, c2, sigma = symbols("C c1 c2 sigma")
    f = Matrix([-C * u**2 + c1 * v**2, sigma * c2 * v])
    assert factor(f.jacobian([u, b]).det() + 2 * C * u * sigma * c2 * diff(v, b)) == 0
    print("PASS end orientation, singular Wronskian and central determinant")


def selected():
    # Logarithmic derivative of sqrt(E_L (E_L+E_R) (1+b)).
    EL, z, d, b, rcos = symbols("EL z d b rcos")
    ER = z * EL
    dL, dR = -d * EL / (1 + b), d * ER / (1 - b)
    deriv = (dL / EL + (dL + dR) / (EL + ER) + 2 * rcos / (1 + b)) / 2
    bound = (rcos - d + d * z / ((1 - b) * (1 + z))) / (1 + b)
    assert factor(deriv - bound) == 0
    # pi>3 and k>3/2 give cosh(pi*k) > 1+(9/2)^2/2 >10.
    assert 1 + Q(9, 2) ** 2 / 2 > 10
    assert Q(1, 3) + Q(5, 9) < 1
    print("PASS angular derivative and strict margin on the shorter side")


if __name__ == "__main__":
    coordinates()
    central()
    selected()
