"""Exact inequalities for the first 7/8 crossing in neg_high_drop.md."""

from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions.")

TARGET = F(7, 8)
CUT = F(16, 25)
TABLE = [
    (F(15, 16), F(".938"), F(".64")),
    (F(".938"), F(".94"), F(".645")),
    (F(".94"), F(".945"), F(".66")),
    (F(".945"), F(".95"), F(".70")),
    (F(".95"), F(".96"), F(".78")),
    (F(".96"), F(".98"), F(1)),
    (F(".98"), F(1), F(2)),
]

REFINED = [
    (F(123, 128), F(".963")),
    (F(".963"), F(".967")),
    (F(".967"), F(".975")),
    (F(".975"), F(".99")),
    (F(".99"), F(1)),
]


def weighted_bound(a, b, x):
    q0 = x + (3 * a - 1) * x**2 - 2 * a * (1 - a) * x**3
    assert q0 > 0
    mu = F(1, 2) + F(13, 48) * x / (1 + 2 * x)
    assert F(1, 2) < mu < 1
    return 12 * b - 4 + 1 / q0 - 12 * (b - TARGET) * mu


def check():
    # j = -V/U, first axis limit 0. At j=3, j_s < 0.
    assert 19**2 < F(15, 2) ** 2 * (12 * TARGET - 4)
    assert 8 * TARGET**2 * (2 * TARGET * (1 - TARGET)) > 1

    # h = r j. Check the affine-in-G bound after clearing r^2.
    assert F(10, 3) < F(37, 8) < F(43, 8)
    for X, H in [(F(1, 4), F(37, 8)), (CUT, F(43, 8))]:
        for G in [TARGET, F(1)]:
            lower = 12 * G - 4 + 1 / (X + 2 * X**2)
            assert (10 - 3 * H) * lower + H * ((6 + H) * G - 2) < 0

    # Bounds on h for the whole prefix, including at the section.
    alpha, H = F(10, 3), F(47, 8)
    for G in [TARGET, F(1)]:
        C = 6 * G - 2
        assert (10 - 3 * H) * 2 * C + H * (C + G * H) < 0
        assert (C + G * alpha) * alpha - 20 > 0
        assert 3 * C + 2 * G * alpha - 15 > 0
        assert 5 * G + 3 * (2 * C - 3) > 0

    # Uniform logarithmic derivative of G'' from the two bounds.
    for l, u, H in [(F(0), F(1, 4), F(37, 8)), (F(1, 4), CUT, F(43, 8))]:
        for x in [l, u]:
            assert F(".95") * H * (1 + F(9, 4) * x) < F(9, 2) * (1 + F(13, 4) * x)

    # Integral at x=16/25.  Truncating exp(9/10) from below suffices.
    assert 1 + F(9, 4) * CUT == F(61, 25)
    assert sum(F(9, 10) ** k / factorial(k) for k in range(5)) > F(61, 25)
    assert F(5, 9) * CUT + F(16, 81) * F(9, 10) == F(8, 15)

    edge = F(15, 16)
    worst = F(0)
    for a, b, x in TABLE:
        assert edge == a < b
        edge = b
        lower = (a - TARGET) / (2 * a * (1 - a))
        if b <= F(".95"):
            assert lower >= F(8, 15)
            lower += CUT - F(8, 15)
        assert lower >= x
        R2 = weighted_bound(a, b, x)
        assert R2 < F(11, 4) ** 2
        worst = max(worst, R2)
    assert edge == 1
    print(f"PASS first crossing, {len(TABLE)} intervals, r² ≤ {worst} < 121/16")

    edge = F(123, 128)
    worst = F(0)
    for a, b in REFINED:
        assert edge == a < b
        edge = b
        R2 = weighted_bound(a, b, (a - TARGET) / (2 * a * (1 - a)))
        assert R2 < F(43, 16) ** 2
        worst = max(worst, R2)
    assert edge == 1
    print(f"PASS refined crossing, {len(REFINED)} intervals, r² ≤ {worst} < 1849/256")


if __name__ == "__main__":
    check()
