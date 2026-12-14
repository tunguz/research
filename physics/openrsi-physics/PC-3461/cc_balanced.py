"""Exact identities and uniform inequalities for CC_BALANCED.md."""

from fractions import Fraction as F

from sympy import Matrix, Rational, diff, simplify, sqrt, symbols

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def oscillator():
    R, q, u, v = symbols("R q u v", real=True)
    b = Rational(1, 4)
    field = {R: b - R**2, q: R * q, u: v, v: -u - R * v}

    def dot(expr):
        return sum(diff(expr, x) * y for x, y in field.items())

    m = sqrt(q) * u
    omega2 = Rational(7, 8) + R**2 / 4
    assert simplify(dot(dot(m)) + omega2 * m) == 0
    energy = dot(m)**2 + omega2 * m**2
    assert simplify(dot(energy) - dot(omega2) * m**2) == 0
    theta = omega2 + R**2 / 2
    integrand = (dot(m)**2 + theta * m**2) / q**2
    assert simplify(2 * v**2 / q - integrand - dot(m * dot(m) / q**2)) == 0

    # Gamma on the linearized central reference in the original s units.
    r = 2 * sqrt(2) * R
    V = -sqrt(2) * v / 3
    F0 = -u / 3
    g2 = -2 * F0 - r * V
    w3 = 4 * r * F0 + (-2 - sqrt(2) * dot(r) + 3 * r**2 / 2) * V
    assert simplify(sqrt(2) * dot(g2) - r * g2 - w3) == 0
    assert simplify(sqrt(2) * dot(w3) + 5 * g2 + 3 * r * w3 / 2) == 0
    B = Matrix([g2, w3]).jacobian([u, v])
    assert simplify(B.det() - 2 * sqrt(2) / 3) == 0
    assert B.subs(R, 0) == Matrix.diag(Rational(2, 3), sqrt(2))


def margins():
    ratio = F(15, 14)
    assert 1 + F(1, 8) / F(15, 16) == F(17, 15)
    assert ratio * F(17, 15) == F(17, 14)
    rmin = F(14, 29)
    # Use 1/(4 Omega_0) > 1/4 and nu < 1 to simplify strict bounds.
    decrease = ((1 + rmin) / ratio - (1 - rmin)) / 4
    error = F(1, 28) + F(3, 28)
    assert decrease - error > F(7, 100)
    assert 2 / ratio - 8 * F(1, 28) > F(3, 2)


if __name__ == "__main__":
    oscillator()
    margins()
    print("PASS central transfer, energy identity and strict derivative margins.")
