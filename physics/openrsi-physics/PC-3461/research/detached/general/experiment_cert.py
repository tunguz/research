"""Exact inequalities and rigorous nodal-side examples for experiment.md."""

from fractions import Fraction as Q
from pathlib import Path
import sys

from flint import ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from nodal_shoot import B
from research.census_brackets import classify


def ball(x):
    return B(x.numerator) / x.denominator


def limit_line():
    assert Q(11, 5) ** 2 < 5 < Q(9, 4) ** 2
    for z, positive in zip(
        map(Q, ("0.5", "1", "10", "32")), (True, False, True, False)
    ):
        base, line = z + 1 / z, Q(3, 2) + z / 4
        # 3/5 < (sqrt(5)-1)/2 < 5/8
        if positive:
            assert base**3 > line**5
        else:
            assert base**5 < line**8
    print("PASS four alternating strict inequalities on the limiting curve")


def verify(name, order, rows, labels):
    sides = []
    steps = 0
    for g, p, K in rows:
        assert 0 < g < 1 and 0 < K < Q(32, 729) and p > 0
        side, sign, count = classify(ball(g), p, ball(K), order)
        assert sign == 1
        sides.append(side)
        steps += count
    assert sides == labels.split()
    print(f"PASS order {order}, {name}, {labels}, {steps} Taylor steps")


def four_intersections():
    K = Q("0.02554")
    times = (-6, -1, 0, 1, 5)
    for mode in ("log g and log(D/p)", "g and q"):
        records = []
        for t in times:
            if mode.startswith("log"):
                g = Q(41, 40) ** t / 10
                y = Q(17, 33) * Q(9, 8) ** t
            else:
                g = Q(1, 10) + t * Q("0.0025")
                q = Q("0.34") + t * Q("0.0265")
                y = q / (1 - q)
            p2 = K / (2 * g * y)
            # Both g and y increase. Verify the worst sign at the right end.
            assert 0 < g < 1 and y > 0 and p2 > g * g
            p = ball(p2).sqrt()
            assert 2 * (1 - ball(g)) * (p - ball(g)) > ball(y) * p
            records.append((g, p, K))
        verify(mode, 4, records, "high low high low high")


def fixed_jets():
    p, D = Q("0.4785"), Q("0.319")
    records = []
    for g in map(Q, ("0.0001", "0.001", "0.01")):
        assert p > g and 2 * (1 - g) * (p - g) > D
        records.append((g, ball(p), 2 * g * p * D))
    verify("fixed p and D", 2, records, "high low high")


if __name__ == "__main__":
    ctx.prec = 220
    limit_line()
    four_intersections()
    fixed_jets()
