"""Exact auxiliary bounds for THRESHOLD_OVERLAP.md. Run without -O."""

from fractions import Fraction as Q
from math import comb, factorial, isqrt
from pathlib import Path
from subprocess import run
from sys import executable

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def check(left, right):
    upper = Q(right)
    assert left < upper, (float(left), float(upper))
    return upper


def root(x):
    return Q(1 + isqrt(x.numerator * 10**24 // x.denominator), 10**12)


def exp_bound(x):
    return sum(x**i / factorial(i) for i in range(60)) + 2 * x**60 / factorial(60)


n = Q(200)
b = Q(1, 12000)
m = (1 - b) / 3
r = Q("1e-5")
z = r / 3
eps = b * b * r
al, be = Q("1.334"), Q(".667")
R = Q(".005")
p = Q(22, 7)


def spectral():
    check(Q(".043895589"), 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) * (1 - eps))
    check(Q("2.49"), 5 / ((b + 2) * (2 * b + 1)))
    check(Q(".59"), 1 - 1 / Q("2.49"))
    check(3, Q("7.5") * Q(".59"))
    check(1 + b * z, "1.001")
    check(Q("7.5") * b * Q(".002"), Q(".01"))
    check((1 + b * z) / (1 - eps / 3), "1.001")
    check(1 / (1 - b) + z, Q("1.001") ** 2)
    check((1 + b * z) / (1 - eps / 3) / 3, ".34")
    check(3 * Q(".34"), Q("2.49"))
    check((1 + 2 * b * z) / (1 - eps), Q("1.01"))
    check(Q("1.01"), Q("2.49"))
    check(6 * be, 5)
    check(3 * Q("1.59") + Q("2.75") + Q("3.75") * b * Q("1.001"), 8)
    check(2 * b * b * Q("6.4"), Q(".0003") ** 2)
    check(z + Q(".0003") ** 2, ".0001")
    s = Q(".155")
    check(Q(".018"), (1 - b) * (Q(".76") * s * s - z - Q("1.73") * Q(".0003") * s))
    check(Q("1.73") ** 2, 4 * Q(".76"))
    check((1 - b) * s + root(10 * (Q(1, 12) + Q("1.6") * b * s / 4)), "1.08")
    check(Q(".83"), (1 - Q("1.08") * s) / Q("1.0001"))
    check(
        Q(".98"),
        1 - 6 * b - Q("1.17") * root(b) - Q("2.13") * Q("7.3") / (n * root(n - 1)),
    )
    u = Q("1.14")
    hl = Q(3) / (n * n * 20)
    check((hl * Q("1.74")) ** 2, (Q(".98") - 1 / u) ** 2 * u * z)
    cl = Q("4.55") / (n**2 * 14)
    check((cl * Q("1.74")) ** 2, (Q(".90") - (1 + Q(35, 6) / n**2) / u) ** 2 * u * z)
    check(u * z, Q(".002") ** 2)
    print("PASS shifted mean, positive spectral gap and confinement")


s = Q(".002")
L = Q(".995")


def bootstrap():
    check(L, 1 - Q("2.2") * s)
    check(Q("2.625") + Q("1.08") ** 2 + 2 * Q("1.08") * s, 4 * L**3)
    t = 2 * root(Q("1.005")) / L
    check(t * t * Q(2, 3), Q("1.7") ** 2)
    check(t * t / 3, Q("1.2") ** 2)
    check(17 / L, 18)
    check((Q("3.34") * Q("1.59") + al * 8 + Q("5.04") * b * s) / L, 17)
    check(3 * 18 + 60 * b + Q("7.5") * b * b * s, 55)
    check(2 * 18**2 + (al + be) * 55**2 + be * Q("7.5") * b**2, 10000)
    q = Q("1.35")
    a = Q(".22")
    check(
        exp_bound(a * q)
        * sum(
            comb(4, i)
            * q ** (4 - i)
            * Q(1, 2) ** i
            * factorial(i)
            / (1 - a / 2) ** (i + 1)
            for i in range(5)
        ),
        64,
    )
    check(6 * 80000, 700**2)
    check(8**4 * 8, 14**4 * L**4)  # 8 times 2^(3/4)
    check((8 * b + 14 * (88 * b + 700 * root(s))) * s, ".9")
    check(
        (Q("1.59") * b + 14 * (Q("3.34") * Q("1.59") + al * 44 + 700 * root(s))) * s,
        "2.75",
    )
    check(3 * Q("2.75") + 2 * Q(".9") + Q("7.5") * b * b * s * s, "10.1")
    check((2 + al + be) * (exp_bound(Q("10.1")) + 12) + 1, 10**5)
    check(6 * 10**5, 800**2)
    for l2, g, limit in [
        (Q("1.59"), Q("3.34") * Q("1.59") + al * 44 + 800, 110),
        (44, 88 * b + 800, 600),
    ]:
        check(l2 * l2 * b + 8 * l2 * g / L, limit**2)
    check((3 * 110 + 2 * 600) * root(b) * s + Q("7.5") * b * b * s * s, ".03")
    check(exp_bound(Q(".03")) * Q(".97"), 1)
    check(Q("7.5") / Q(".97"), Q("2.8") ** 2)
    check(Q(15) / Q(".97"), 16)
    check((3 * Q("1.59") + 4 + Q("7.5") * b * s) / 2, "4.5")
    check((9 + 6 * s) / L**2, 10)
    check(Q("5.04"), 4 * 3 * L**2 * (1 - 110 * root(b) * s))
    for x, y in [("1.59", "1.6"), ("4.5", "4.6"), ("2.8", "2.9"), (4, "4.1")]:
        check(Q(x) ** 2, Q(y) ** 2 * L)
    print("PASS logarithmic and Hardy estimates, phase norms")


def capture():
    check(Q(35, 6) * 2 * s, Q("7.2") * R)
    check(Q("34.1") * Q("2.53") / n**2, ".003")
    a = Q("1.04")
    check(exp_bound(Q(".03")), a)
    q = Q("1.0001")
    check(1 / (1 - Q(".003") * R), q)
    check(a * (Q(2, 3) * Q("1.6") + al * 4 * Q("2.9")) / 2, 9)
    check(a * (2 * Q("1.6") + al * 4 * Q("2.9") + be * Q("6.01") * Q("4.1")) / 2, 19)
    check(q * (2 * Q("1.08") * Q("4.6") + 19) + Q("1.2") * 10, 42)
    check(q * 9, 10)
    check(
        Q("1.7") * 2 * s + q * Q("1.005") * Q("34.1") * Q("2.53") * R * Q("1.6") / n,
        ".011",
    )
    check(2 * n + 1, Q("1.42") ** 2 * n)
    check(Q("1.42") * 15 / n**2, ".001")
    check(Q(".401") * (Q(".751") + Q("1.3") / 14) * 42 + Q("1.3") * 10 / 14, 32)
    check(
        2 * Q("1.6") ** 2 + Q(5, n) * Q("1.6") ** 2,
        (Q("2.4") - Q("1.3") * Q(".011")) ** 2,
    )
    check(Q("2.4") / (1 - 32 * s), "2.6")
    for x, y in [
        ("1.6", "1.2"),
        (2, "1.2"),
        ("2.6", "1.5"),
        ("4.6", "3.2"),
        (10, "5.5"),
        ("2.9", "3.6"),
        ("4.1", 4),
        ("1.7", "1.02"),
        ("1.2", ".73"),
        (Q("7.5") * b * s, ".01"),
    ]:
        check(Q(x) * s, Q(y) * R)
    # Lower bound for the entropy at a captured profile.
    check(
        (1 + Q("7.5") * Q(".14") / 3) * r / (Q(".97") * L)
        + Q("7.5") * b * s * s * Q("1.6") * s,
        3 * Q(".0022") ** 2,
    )
    print("PASS chart capture inside radius 0.0022")


def complex_tail():
    a = Q("1.0001")
    F = Q("1.2")
    g = Q("1.02")
    D = Q(34)
    PI = Q(".29")
    w = Q("1.28")
    ch = Q(".401")
    check(al * a / Q(10, 3), ch)
    # Bound the full complex difference C - 2/5, using b(λ-2)=(10+2b)/3.
    check(a * (Q(6, 5) * b / 10 + Q(".4") * Q(".003") * R), ".001")
    check(25 + 81, Q("10.3") ** 2)
    check(Q("10.3") * R, ".052")
    check(D * 15 / n**2, ".013")
    check(Q(".001") * 16 + ch * (Q(".013") + 17 / 14) + Q("1.6"), "2.14")
    check(Q("2.14") + Q(".01") * 5 * Q(".4") + Q(".4") * Q(".051"), "2.3")
    check((Q(".2") * Q("29.1") + 3 * Q("2.3")) * R, ".065")
    check((Q(".8") * Q("29.1") + 3 * Q("2.3")) * R + Q(".01"), ".162")
    check(Q(".05") + 2 * b * Q(".75") * Q(".003"), ".051")
    check(Q(".051") + Q(".013"), ".065")
    check(2 * Q(".051") + 106, 108)
    check(
        Q("10.3") + Q(".003") / R + Q(".003") * Q("1.21") + a * F * Q(10, 3) / (14 * n),
        11,
    )
    check((11 + g * g) ** 2 / 3, Q(7) ** 2)
    check(1, Q(".578") ** 2 * 3)
    check(p * g * Q("1.02"), Q(".017") / R)
    check((Q(".017") * Q(".73") / R + 7) ** 2 / 2, 7**2)
    check(Q(35, 6) * 11 + Q(35, 4) * g * g, 74)
    # Simple eigenvalue correction and conversion from tau to delta.
    check(
        Q("4.5") * Q("2.53") * (74 + Q("7.2") ** 2 / Q(".91")) / n**2
        + 2 * (34 * Q("2.53") / n**2) ** 2,
        ".04",
    )
    print("PASS complex leading terms, flux and eigenvalue errors")
    # Quadratic source in the U equation.
    Fd, vd, jd = Q(".052"), Q(".065"), Q(".162")
    B = check(a * (2 * F**2 + al * Q("3.6") ** 2 + be * 16) / 2, 16)
    dB = check(
        (2 * Fd * (2 + Fd) + al * vd * (6 + vd) + be * jd * (6 + jd)) / 2
        + Q(".0001") * B,
        ".75",
    )
    dU = check(
        2 * Q(".003") * Q("3.2") * a
        + dB
        + Q(".0001") * B
        + 7 * R * Q("5.5")
        + Q(".578") * 108 * R,
        "1.3",
    )
    # Pair with w-1 to improve the near-pole inverse estimate.
    check(16 / (3 * Q("3.14") ** 2), Q(".74") ** 2)
    check(PI * Q("1.34") + Q(".74"), Q("1.2"))
    check(Q(1) / (1 - Q(".25") - 1 / (2 * n)), Q("1.34"))
    dF = check(
        PI * (Q(".001") * 16 + ch * (Q(".013") + Q(".75") * dU))
        + Q("1.2") / n * (ch * D / 14 + Q("3.2")),
        ".15",
    )
    # T up to a polynomial of degree two.
    dt = check(Q(".74") * Fd + 7 * R, ".074")
    dg = check(
        w * (7 * R * (Q(".73") + Q(".578")) + Q(".003") * R * Q(".73") ** 2), ".06"
    )
    T = check(
        dF + dt + (dg + Q(".04")) / (1 - b) + b * (w + Q("1.02")) * a * F**2 / 2, ".33"
    )
    # Entropy tail with low modes removed.
    H = check((3 * F**2 + 2 * Q("3.6") ** 2 + 16) / 2, 24)
    entropy = check(
        (3 * Fd**2 + 2 * vd**2 + jd**2) / 2
        + 12 * Q(".065") * R
        + (Q(".017") * a + Q(".0001")) * H,
        ".45",
    )
    check(Q("7.51") * T + entropy, 3)
    print("PASS complex remainder modulo degree two < 3 R^2")


def radial():
    x = Q(".44")
    check(Q("7.51") * Q("4.55") / (n * n * 14), ".000062")
    check(x * x * (9 - 11 * x * x + 4 * x**4) / (1 - x * x) ** 3, Q("1.62") ** 2)
    y = Q(".1")
    check(y * y * (9 - 11 * y * y + 4 * y**4) / (1 - y * y) ** 3, Q(".31") ** 2)
    check(Q(".000062") / Q(".000029") + 3 * Q(".31"), Q("6.56"))
    check(Q(".000062") / Q(".0005") + 3 * Q("1.62"), Q("6.56"))
    check(Q("7.5") * (2 + 1 / n) / (1 - b), "15.1")
    check(Q("15.1") * (1 + 3 * r) ** 2, 16)
    assert 16 / r == 1600000
    print("PASS radial derivative and simultaneous order block")


if __name__ == "__main__":
    for name in ("verify_odd_rigidity", "verify_phase_chart"):
        run(
            [executable, "-B", name + ".py"],
            cwd=Path(__file__).resolve().parent,
            check=True,
        )
    spectral()
    bootstrap()
    capture()
    complex_tail()
    radial()
