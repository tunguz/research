"""Symbolic and rational checks of the two-ended estimates in positive_end.md."""

from fractions import Fraction as Q

import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions to check the two-ended estimates.")


def identities():
    g, p, d, q, w = sp.symbols("g p d q w", positive=True)
    jets = sp.Matrix([g, (1 - q) * w, q * w])
    chi = sp.Matrix([-g, -3 * q * (1 - q), (2 - 3 * q) * w])
    assert (
        jets.jacobian([g, q, w]) * chi - sp.diag(-1, 2, -1) * jets
    ).expand() == sp.zeros(3, 1)
    fields = sp.Matrix([2 * g * p * d, g**2 * p, -sp.log(p) / 2])
    assert fields.jacobian([g, p, d]) * sp.Matrix([-g, 2 * p, -d]) == sp.Matrix(
        [0, 0, -1]
    )

    G, A, b, U, V, j, c, a, h = sp.symbols("G A b U V j c a h")
    Y = sp.Matrix([G, A, b, U, V])
    f = sp.Matrix(
        [A, U - b * A / 2, b**2 / 2 + 2 - 6 * G, G * V - b * U, 3 * b * V / 2 - 10 * U]
    )
    reverse = sp.diag(1, -1, -1, 1, -1)
    assert (f.xreplace(dict(zip(Y, reverse * Y))) + reverse * f).expand() == sp.zeros(
        5, 1
    )
    assert sp.expand(a**2 + a * (h - a) + (h - a) ** 2 - (a**2 - a * h + h**2)) == 0
    P = 2 * G * (1 - G) - b * A + U - A**2 / G
    P_s = sum(P.diff(X) * z for X, z in zip(Y, f))
    assert sp.expand(P_s.subs(A, 0) - (G * V - 2 * b * U)) == 0
    print("PASS both fixed quantities, orientation, flux and extremum identity")

    b_s = f[2]
    j_s = -10 + 5 * b * j / 2 - G * j**2
    assert sp.cancel(((f[4] - j * f[3]) / U).subs(V, j * U) - j_s) == 0
    assert (
        sp.expand(
            j_s.subs(j, c * b)
            - c * b_s
            - (-10 - 2 * c + 6 * c * G + (2 * c - G * c**2) * b**2)
        )
        == 0
    )
    assert sp.expand(j_s.subs(j, b) - b_s - (2 - G) * (b**2 - 6)) == 0
    assert (
        sp.cancel(
            j_s.subs({j: 12 * b / (b**2 + 4), G: (b**2 + 4) / 12})
            + 10
            - 18 * b**2 / (b**2 + 4)
        )
        == 0
    )
    e = G * j - b
    assert (
        sp.cancel(
            A * j
            + G * j_s
            - b_s
            - (A / G * (e + b) + b**2 - 2 - 4 * G + b * e / 2 - e**2)
        )
        == 0
    )
    assert sp.expand(3 * (b**2 - 2 - 4 * G) - 2 * (b**2 - 5 + b_s)) == 0
    assert (
        sp.cancel(
            (f[1] - c * f[4]).subs({A: c * V, U: V / j})
            - V * ((1 + 10 * c) / j - 2 * b * c)
        )
        == 0
    )
    print("PASS Riccati, moving barriers and excess derivative")


def constants():
    big = Q("2.83")
    assert big**2 > 8
    m = Q(".82")
    assert 6 * m > 4 and big**2 / 4 + 4 - 6 * m < 2 * m**3
    m = (Q("2.25") ** 2 + 4) / 12
    assert 6 * m > 4 and 3 - 3 * m < 2 * m**3
    for B, M in [
        ("2.35", ".82"),
        ("2.4", ".82"),
        ("2.4", ".85"),
        ("2.5", ".86"),
        ("2.6", ".9"),
    ]:
        assert (Q(B) ** 2 + 4) / 12 < Q(M)
    lo, hi = Q("2.4"), Q("2.6")
    assert 12 * lo / (lo**2 + 4) < 3 and 12 * hi / (hi**2 + 4) > hi
    assert 18 * lo**2 / (lo**2 + 4) > 10
    small = Q("2.25")
    assert 18 * small**2 / (small**2 + 4) > 10 and 12 * small / (small**2 + 4) < 3
    assert Q("1.5") * hi**2 > 10 and 10 * hi - 26 >= 0
    # Concave quadratic lower bound in b for j_s at j = 4.
    for b in [Q("2.35"), hi]:
        assert -10 + 10 * b - 16 * (b**2 + 4) / 12 > 0
    assert Q("1.5") * lo * 4 > 10
    assert Q(".14") * 3 == Q(".42")
    assert Q(".17") * lo / 2 > Q(".14")
    assert Q(5, 26) * hi / 2 == Q(1, 4)
    print("PASS flux exclusions, warp thresholds and baseline barriers")

    for c in [Q("1.07"), Q("1.5")]:
        assert 2 * c - c**2 > 0 and 6 * c - c**2 * lo**2 < 0
        assert -10 + 4 * c + (2 * c - c**2) * lo**2 > 0
    jmin = Q("1.5") * lo
    assert jmin == Q("3.6") and Q("1.5") * lo * jmin > 10
    assert Q(".14") * (2 * lo * jmin - 10) > 1
    assert lo**2 - 5 == Q(".76") and big - lo == Q(".43")
    height = Q(".07") * big
    duration = (big - lo) / Q(".76")
    t0 = (big - lo - Q("1.5") * height) / Q(".76")
    area = height * (t0 + (duration - t0) / 2)
    assert 0 < t0 < duration and area < Q(".074")
    x = Q(".074")
    assert 1 + x + x**2 / (2 * (1 - x / 3)) < Q("1.077")
    assert Q("1.077") * Q(".148") < Q(".16")
    assert -10 + Q("7.5") * 3 / Q("1.07") - 9 > 0
    assert max(Q(".148") * 3, 20 * Q(".16") / (3 * lo)) < Q(".47")
    assert Q(".17") * lo / 2 > Q(".16")
    print("PASS wider comparison, integrated growth and exponential estimate")

    lo, hi = Q("2.35"), Q("2.5")
    c = Q("2.9")
    assert hi**2 > 6 and big < c < 12 * hi / (hi**2 + 4)
    for b in [lo, hi]:
        assert -10 + Q("2.5") * c * b - c**2 * (b**2 + 4) / 12 > 0
    assert c * Q(".16") < Q(".47") and Q(".17") * lo / 2 > Q(".16")
    jmin = Q("1.5") * hi
    assert jmin == Q("3.75") < 4 and Q("1.5") * lo * jmin > 10
    assert Q(".115") * (2 * hi * jmin - 10) > 1
    print("PASS combined bounds")

    for c in [Q("1.17"), Q("1.5")]:
        assert 2 * c - c**2 > 0 and 6 * c - c**2 * lo**2 < 0
        assert -10 + 4 * c + (2 * c - c**2) * lo**2 > 0
    assert -10 + Q("7.5") * 3 / Q("1.17") - 9 > 0
    assert big - lo == Q(".48") and lo ** 2 - 5 == Q(".5225")
    x = Q(".147")
    assert Q(".48") ** 2 / (3 * Q(".5225")) < x
    assert (1 + x + x**2 / (2 * (1 - x / 3))) * Q(".14") < Q(".163")
    assert Q(".163") * 3 < Q(".5")
    assert Q(".17") * lo / 2 > Q(".163")
    assert Q("1.5") * lo > Q("3.5") and Q("1.5") * lo * Q("3.5") > 10
    assert Q(".16") * (2 * lo * Q("3.5") - 10) > 1
    print("PASS extended comparison and integrated bounds")


if __name__ == "__main__":
    identities()
    constants()
