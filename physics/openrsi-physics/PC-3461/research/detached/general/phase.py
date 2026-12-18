"""Check the algebra and constants in phase.md. No interval integrations."""

from fractions import Fraction as Q
from math import factorial

from sympy import expand, symbols

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def exp_bounds(x):
    """Degree-16 Taylor lower bound and geometric majorant for the tail."""
    x = Q(x)
    assert 0 < x < 18
    lo = sum(x**i / factorial(i) for i in range(17))
    return lo, lo + x**17 / factorial(17) / (1 - x / 18)


def identities():
    G, L, J, X, h, v, p, r = symbols("G L J X h v p r")
    D = 6 * G + L + J - 4
    Z = p**2 - 3 * p * v + 3 * v**2
    rates = {
        X: v,
        h: -p,
        r: 6 * G - 2 - r * r / 2,
        v: 2 * G + L - 2 - r * v / 2,
        p: r * p / 2 - Z,
    }

    def ds(f):
        return expand(sum(f.diff(var) * rate for var, rate in rates.items()))

    t = -3 * X - h
    C = 3 * X**2 + 3 * X * h + h**2
    B = -D + (6 * G - 3 * L + 3 * J) * X - (L - 2 * J) * h
    phi = -ds(C) - 4 * p - r * h
    assert expand(3 * C - t**2 + t * h - h**2) == 0
    assert expand(4 * C * Z - ds(C) ** 2 - 3 * (X * p + h * v) ** 2) == 0
    assert (
        expand(
            ds(phi)
            - B
            - Z
            - h * r * r / 2
            - r * ds(C) / 2
            + (3 * X + 2 * h - 1) * (D + Z - r * p)
        )
        == 0
    )
    print("PASS virial identity modulo energy and determinant identity")


def initial():
    assert exp_bounds("1.1")[0] > 3 and exp_bounds("2.6")[0] > 13
    assert 3 * Q("1.1") + 1 == Q("4.3")
    assert (Q("2.6") + 1) / 3 == Q("1.2")
    assert all(h + Q("3.3") + Q("3.63") / h < 104 for h in (1, 100))
    assert (1740 - 4 * 14 - 300) ** 2 > 4 * 10400 * 46
    assert 4 * 1740 + 51 * 328 < 24000
    den = lambda y: 2 + 2 * y + y * y
    x, t = Q(".225"), Q(".325")
    assert 3 * x + t == 1
    assert min(2 * x * x / den(x), t * t / den(t)) > Q(1, 27)
    assert 24000 * 27 == 648000 and 3 * 3**2 == 27
    assert den(Q("1.2")) < 6 and den(Q("4.3")) < 30
    assert 9 * 3 + 30 == 57
    assert exp_bounds(".75")[1] * Q(9, 4) < 5
    assert 6 * Q("2.2") * 16 + 2 < 214
    assert (142 - 4 * 5 - 3) ** 2 > 4 * 214 * 16
    assert 2 * (284 + Q("40.5") * 13) < 1634
    assert 4 * 57 * 1634 + 1 < 380000
    assert 760000 * 1634 < 3 * 20400**2
    assert 648000 + 380000 * (2**7 - 1) < 49 * 10**6
    print("PASS outer pieces and first seven dyadic reductions")


def dyadic():
    assert Q(16, 128) < Q(1, 2) ** 2 / Q("1.5")
    assert exp_bounds((Q("1.5") / 2 + Q("1.5") / 128) / 2)[1] < Q("1.5")
    assert exp_bounds(4)[0] > 7
    assert Q(1, 2) + 2 + Q(1, 4) < 3
    assert Q(1, 2) + Q("2.4") ** 2 / (4 * (3 - Q(3, 8))) < 3
    assert 3 * Q(20, 128) < 1
    assert Q(142, 128) < Q(3, 8) * 4
    assert 6 + Q("1.5") * 2 + Q("1.5") * 20 / 128 < 10
    assert 10 * 20 + 2 == 202 < 3 * 9**2
    assert Q("1.5") + Q(2, 128) < Q("1.52")
    assert exp_bounds("1.52")[1] < 5
    assert 2 + 2 * Q("1.52") + Q("1.52") ** 2 < 8
    assert 9 * 2 + 8 == 26
    assert 6 * 2 * 202 + 2 == 2426
    assert (1500 - 4 * 20 - 10) ** 2 > 4 * 2426 * 202
    assert 10 + 2 * 20 == 50
    assert 2 * (3000 + Q("40.5") * 50) <= 10100
    assert 5 * 10100 + 70 < 51000
    assert 51000 + 4 * 26 * 10100 < 1110000 < 1200000 - 3
    print("PASS natural scale, integrated virial and height halving")


def phase():
    assert 2400000 * 10100 < 3 * 90000**2
    assert 6 * 9 * 2 == 108 < 91000 - 90000
    assert Q(5, 7) ** 2 > Q(1, 2)  # geometric sum less than 7/2
    assert 72000 + 7 * 20401 + 6 * 12 + 91000 * Q("3.5") / 11 < 250000
    om = Q("1.3")
    assert om**2 < Q(15, 8)
    defect = Q(35, 2) * 250000 + Q(35, 16) * (12 * 250000 + 12)
    assert defect / om + 2202 * Q(22, 7) < 9000000
    assert 91000 * Q("3.5") < 320000
    assert 30**2 - 1 > 27 * 30
    assert 40 * 30 == 1200
    err = Q(35, 2) * 320000 + Q(35, 16) * (12 * 320000 + 1200)
    assert err < 15000000 and err / om < 12000000
    assert Q(35, 32) * 20 / om < 17
    assert 12000000 * exp_bounds(2)[1] ** 17 / 2**130 < Q(1, 2 * 10**16)
    print("PASS uniform phase defect and relative transfer bound")


def scales():
    assert (
        3 * 512 * Q("1.5") + 1200000 * Q("3.5") * 512 + 49 * 10**6 + 32
    ) < 2210000000
    assert 202 < 512**2 / 2 and 20 < 512**2
    small = Q(1, 8)
    assert 4 * small**2 + 108 * (small + Q(1, 512)) / 512 < Q(".31") ** 2
    assert Q(".31") + Q(2, 32) + 2 * small < 1
    assert 54 * (1 + Q(8, 512)) / 512 < Q(".11") < small
    assert Q(3, 4) * (2 * 10**10 - 2201) - 2 * 2210000000 >= 10**10
    assert 2202 + Q(8, 3) * 2210000000 < 6 * 10**9
    assert 49 * 10**6 + 1200000 * (Q("3.5") + 260) + 3 + 100 < 370000000
    assert Q(3, 4) * (4 * 10**9 - 2201) - 2 * 370000000 >= 2 * 10**9
    assert 2202 + Q(8, 3) * 370000000 < 10**9
    assert 2**260 > 10**76 and 2**260 > 20 * 10**74
    assert 2**260 > 404 * 10**72 and 2**130 > 54 * 10**35
    print("PASS order bounds for both interior comparisons")


def slopes():
    assert 6 * Q(".99999") - 4 > Q(".6") * Q("3.15")
    assert 9000000 + 2 * 1614 < 9010000 and Q(20, 3) < 7
    assert 1 + Q(9000000) / Q("1.3") < 7000000 and Q(22, 7) / Q("1.3") < 3
    assert 6 * 128 < 1000 and exp_bounds(Q(2, 3))[1] < 2
    assert 3 * (2400000 / Q(6) + Q(1, 2) + Q(9, 2) * 91000) + 1 < 2500000
    assert Q(1, 2) < Q(".55") ** 2 * Q("1.3") ** 2
    assert (
        Q(3, 2) * 1614 + Q(98000000, 24) + 1 + 18 * 250000 + 480000 + Q(".55") * 9000000
    ) < 15000000
    print("PASS total length and global slope bound")


if __name__ == "__main__":
    identities()
    initial()
    dyadic()
    phase()
    scales()
    slopes()
