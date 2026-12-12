"""Exact checks for SIMPLE_RAYS.md. Run without -O. Requires SymPy."""

from fractions import Fraction as F
from sympy import Rational as Qq, factor, symbols, Matrix

from verify_exterior_identities import state, rhs, dot, check_system, check_zero

if not __debug__:
    raise RuntimeError("Do not disable assertions")


def check_terminal():
    b, v, c, z = state
    Y = (c * c + 2 * c + 4 * z) / 6
    N = dot(Y) - Y * (2 * (2 * b + v - Qq(1, 2)) - (b - Qq(1, 2) + v / 3 - c / 2))
    g = rhs[1] + b * (6 * b + 4 * v)
    check_zero(
        36 * N
        + (
            30 * b * c * c
            + 24 * b * c
            + 48 * b * z
            + 3 * c**3
            + 10 * c**2 * v
            + 3 * c**2
            + 20 * c * v
            + 12 * c * z
            - 6 * c
            + 16 * v * z
            + 24 * z
        ),
        dot(N) + 3 * b * N + 5 * g * Y / 3,
        dot(g) - g * (-1 + 2 * b + 4 * v / 3 - c / 2),
        rhs[2]
        - (
            c * (c - 1) / 2
            + (2 - 8 * b + c) * v
            - 4 * v**2 / 3
            + 2 * b * c
            + 2 * g
            - 12 * b * b
        ),
    )
    J = 6 * N / (g * Y)
    check_zero(dot(J) - (Qq(3, 2) - 8 * b - 3 * v - g * J / 6) * J + 10)

    # S=s/x, a= -Q_x/x. The moment and barrier bounds.
    S, a = symbols("S a")
    check_zero(
        (S - c / 2 + a) * (S + c / 2) - (S * S + a * S - a * (-c) / 2 - c * c / 4)
    )
    B = F(1, 256)
    assert F(".3099") ** 2 - 8 * B > F(".254") ** 2
    assert 2 / (F(".3099") + F(".254")) < F("3.55")
    D = F("2.04")
    assert 2 / (1 - F("3.55") * B) < D
    T = 2 * D * B
    assert T < F(".016")
    p = F(16, 3) + 24 * T
    assert p * 2 * D < 24
    mass = 6 * p * D * D
    assert mass < 144
    assert F(3, 2) * D * D + (1 + 3 * D * B) * mass < 200
    V = 200 * B * B
    G = 160 * B * B
    C = F("1.04")
    assert C * (C - 1) / 4 > V + 2 * V * V / 3 + C * V / 2 + B + 6 * B * B + 4 * B * V
    assert (2 * C - 1) / 4 > V / 2
    assert 2 * D * B < F(".02")

    d = F(".492")
    h = F(".508")
    assert d < F(1, 2) - B - V < F(1, 2) + B + V < h
    low = F(3, 2) - 8 * B - 3 * V
    high = F(3, 2) + 3 * V
    j = F(15, 2)
    assert 6 * high < 10 < j * (low - G * j / 6)
    # Upper bounds on the logarithmic norm by rows, weights 1,3,1/32.
    fv = G + 6 * B**2 + 4 * B * V
    fg = (1 + 2 * B + 4 * V / 3 + C / 2) * G
    fc = (
        F("0.125")
        + (2 + 8 * B + C) * V
        + 4 * V * V / 3
        + 2 * B * C
        + 2 * G
        + 12 * B * B
    )
    assert max(F(".02") * F("1.02"), C * (C - 1)) / 2 < F(".125")
    assert -1 + 2 * B + 4 * V / 3 + F(".02") / 2 < 0
    assert max(
        fv / d**2 + 1 / (3 * d),
        3 * (fg / d**2 + G * (F(4, 3) + 16) / d),
        (C - F(1, 2) + V + 2 * B) / d
        + (fc / d**2 + (2 + 8 * B + C + 8 * V / 3 + F(2, 3)) / d) / 32,
    ) < F("1.7")
    assert (low - G * j / 3) / h > F("2.8")
    fJ = max(j * high - 10, 10 - 6 * (low - G * j / 6))
    assert 3 * j / d + fJ / d**2 + j * j / (18 * d) < 65
    assert F(65, 1) / F("1.1") < 101
    print("PASS endpoint barriers, signed moment and variational growth")


def check_early():
    R, x, D, L, Q, d, G = symbols("R x D L Q d G")

    def flow(f):
        vari = (R, x, D, L, Q, d, G)
        rate = (
            6 * G - 2,
            1,
            6 * G * R / D,
            2 * d * L / Q,
            R,
            1 - L,
            G * ((R - x) / 3 - d) / Q,
        )
        return Q / D * sum(f.diff(t) * r for t, r in zip(vari, rate))

    z = R / D
    e = (R + 2 * x) / (3 * D)
    r = (R + 2 * d) / D
    w = 6 * G * Q / D**2
    ell = Q * L / D**2
    eng = 3 * Q + (R - x) * (2 * R + x) / 3 - Q * (L - 1) - R * d - d * d - 6 * Q * G
    for t in (
        flow(D) - w * z * D,
        flow(z) - (1 - z * z) * (w - Qq(1, 2)),
        flow(e) - w * (Qq(1, 3) - z * e),
        flow(w) - w * (2 * z * (1 - w) - (r + e) / 2),
        flow(r) - w + 2 * ell + z * w * r,
        (r * r + 3 * e * e) / 4 + w + ell - 1 + eng / D**2,
    ):
        check_zero(factor(t * D**6).subs(D**2, R**2 + 4 * Q))
    # Bound exp(1.641/8) using four equal steps.
    assert 1 / (1 - F("1.641") / 32) ** 4 < F("1.25")
    print("PASS compact variables and short-time majorant")


def check_cylinder():
    b, m, c = symbols("b m c")
    T = Matrix([[2 * b, b / 2], [b / 2, 1]])
    A = Matrix([[0, 1], [-2 * b, -b]])
    y = Matrix([m, c])
    assert A.T * T + T * A == -b * T
    check_zero((y.T * T * y)[0] - 2 * b * (m + c / 4) ** 2 - (1 - b / 8) * c * c)
    D = T.inv() * (b * T.diff(b))
    check_zero(
        D.trace() - (1 - b / 4) / (1 - b / 8),
        D.trace() ** 2 - 4 * D.det() - 1 / (1 - b / 8) ** 2,
    )

    def dual(x, y):
        w = Matrix([x, y])
        return (w.T * T.inv() * w)[0]

    check_zero(
        dual(2, 1) - 2 / b - 1 / (4 * (1 - b / 8)),
        dual(-b, Qq(1, 4) - 3 * b / 2)
        - b / 2
        - (Qq(1, 4) - 5 * b / 4) ** 2 / (1 - b / 8),
    )
    l, h = F(7, 16), F(9, 16)
    m, c = F("1.11"), F("1.04")
    assert m * m * (2 * l) * (1 - l / 8) > 1 and c * c * (1 - h / 8) > 1
    assert (1 / F(".7") + l) ** 2 < 8 * l
    assert (1 - 1 / F("1.37")) ** 2 > h / 8
    assert 2 / l + 1 / (4 * (1 - h / 8)) < F("2.21") ** 2
    assert h / 2 + (F(1, 4) - 5 * h / 4) ** 2 / (1 - h / 8) < F(".72") ** 2
    assert 2 * F(".54") * (1 - h / 8) > 1
    s = F(1, 80)
    u = F(1, 64)
    P = F(5, 32)
    B = F("10.1")
    assert 2 * h * F(".7") ** 2 < F(".75") ** 2
    assert -l / 2 + F(".54") * (F(1, 16) + u) + F(".75") * s < 0
    assert 2 * u * u / 3 + c * s * u / 2 + c * c * s * s / 4 + F(".72") * s < u
    growth = 2 * l - F(1, 2) - u - l * P
    assert growth > F(".291")
    rel = F(".54") * (F(1, 16) + u) + (F(".75") + F("1.37")) * s
    assert (growth - rel) * B > F("2.21")
    assert (m + 3 * c / 2) * s + (F(".72") + c * (u + c * s) / 2) * B * s < (
        1 + growth - 4 * u / 3 - c * s / 2
    ) * P
    assert 3 * (h - F(1, 2)) - u - c * s / 2 > 0
    g = 6 * h * h - 4 * h * u - u - c * s * u / 2 - c * c * s * s / 4 - F(".72") * s
    assert (g / (3 * h)) ** 3 * (1 - m * s) > 1
    assert max(c, 2 * l * m) * s < u
    H = F("1.63")
    assert 1 / (2 * l) + F(3, 2) < H**2
    assert max(c * B * H, 1 / l + 2 * l * m * B * H) < 20
    print("PASS variable angular norm and cone through arbitrarily long passages")


check_system()
check_terminal()
check_early()
check_cylinder()
