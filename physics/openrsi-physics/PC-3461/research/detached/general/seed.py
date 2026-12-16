"""Exact algebra for the response at the homogeneous bifurcations. See seed.md."""

import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions.")


def identities():
    l, m, g, p, D, beta = s.symbols("l m g p D beta", positive=True)
    lam = l * (l + 1)
    root, b = (lam - 6) / (3 * lam - 8), 10 / (3 * lam - 8)
    jets = {g: m, p: 2 * m * (1 - m), D: 2 * m * (1 - m) * (1 - 2 * m)}
    K = 2 * g * p * D
    W = -s.Rational(10, 3) * (D - 2 * (1 - g) * (p - g))
    normal = [
        s.factor((x / K * K.diff(x) + beta * x * W.diff(x)).subs(jets))
        for x in (g, p, D)
    ]
    assert s.simplify(normal[0] - 1 + 20 * beta * m * (1 - 2 * m**2) / 3) == 0
    assert s.simplify(normal[1] - 1 - 20 * beta * (1 - m) * jets[p] / 3) == 0
    assert s.simplify(normal[2] - 1 + 10 * beta * jets[D] / 3) == 0
    ng, np, nd = normal
    dy = (np - nd) / (np + nd)
    dx = (1 - m) * (1 - 2 * ng / (np + nd))
    scale = 20 * beta * m * (1 - m) / 3
    assert (
        s.factor(dx - (1 + m) * dy)
        == s.factor(dy - scale * (3 - 4 * m) / (2 + scale))
        == 0
    )
    radial = (D * W.diff(D) + p * W.diff(p)).subs(jets)
    assert s.simplify(radial - 20 * m * (1 - m) / 3) == 0
    k0 = K.subs(jets)
    B = s.factor(m * k0.diff(m) / k0)
    Bl = s.factor(B.subs(m, root))
    assert s.factor(Bl - 25 * lam / ((lam - 1) * (lam + 4))) == 0
    bracket = (
        -s.Rational(1, 2)
        + m / (4 - 2 * m)
        + 2 * (1 - m) * (1 - 2 * m) / ((2 - m) * (3 - 4 * m))
    )
    assert s.factor(bracket / radial + 3 / (20 * m * (2 - m) * (3 - 4 * m))) == 0
    assert s.factor(s.diff((6 - 8 * m) / (1 - 3 * m), m) - 10 / (1 - 3 * m) ** 2) == 0
    c = (
        3
        * s.sqrt(3)
        * 10
        / (20 * (2 - root) * (3 - 4 * root) * Bl * b**2 * (2 * l + 1))
    )
    assert s.limit(s.factor(4 * s.sqrt(3) * c / l**5), l, s.oo) == s.Rational(
        729, 62500
    )
    print("PASS log-jet normal, divided radial normalization and fifth-power limit")


def bound():
    from fractions import Fraction as F

    # Valid for lambda>=20, using |P_l|<=1 and the L2 norm of P_l.
    majorant = F(6, 1000) * F(5, 4) * 13 * 9 * F(20, 18) ** 2 / 14
    assert majorant < F(2, 25)
    assert 1 - F(20, 9) * F(2, 25) > F(4, 5)
    assert 1 + F(20, 3) * F(2, 25) * F(4, 9) < F(5, 4)
    assert 1 - F(10, 3) * F(2, 25) * F(4, 9) > F(4, 5)
    print("PASS uniform bounds on all three components")


def constants(n):
    l = n + 3
    lam = l * (l + 1)
    b = s.Rational(10, 3 * lam - 8)
    m = (1 - b) / 3
    B = s.Rational(25 * lam, (lam - 1) * (lam + 4))
    cubic = 0
    if not l % 2:
        f = s.factorial
        cubic = f(l) ** 3 / f(3 * l + 1) * (f(3 * l // 2) / f(l // 2) ** 3) ** 2
    beta = (
        6
        * B
        * (13 * lam - 8)
        * (2 * l + 1)
        * cubic
        / (b**3 * lam * (lam - 2) ** 2 * (lam - 6) * (3 * lam - 8))
    )
    p = 2 * m * (1 - m)
    D = p * (1 - 2 * m)
    N = (
        1 - 20 * beta * m * (1 - 2 * m**2) / 3,
        1 + 20 * beta * (1 - m) * p / 3,
        1 - 10 * beta * D / 3,
    )
    c = 3 * s.sqrt(3) * 10 / (20 * (2 - m) * (3 - 4 * m) * B * b**2 * (2 * l + 1))
    return m, b, beta, N, s.factor(2 * s.sqrt(3) * c * (N[1] + N[2]))


if __name__ == "__main__":
    identities()
    bound()
    for n in range(12):
        m, b, beta, N, r = constants(n)
        if n == 1:
            assert s.factor(
                -m * beta * (2 * b) ** 3 / (3 - 2 * m / (1 - m) - 2 * m / (1 - 2 * m))
            ) == -s.Rational(27, 241670)
        print("order", n, "beta", beta, "response magnitude", float(r))
