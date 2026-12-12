"""Exact checks on the discovery-independent verifier and deformation formulas."""

import gzip
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from lens import D, F, S, PI_LO, PI_HI, lens, high, envelopes
from verify import verify


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def vec(a, b):
    k = 1 + a * a + b * b
    return (Q(2 * a, k), Q(2 * b, k), Q(2 - k, k))


def accel(u, x):
    # Differentiate exp(sS)u / ||exp(sS)u||, without normalizing the
    # basis of symmetric matrices. Diagonal directions get weight two.
    for i in range(3):
        for j in range(i, 3):

            def mul(y):
                z = [0] * 3
                z[i] = y[j]
                z[j] = y[i]
                return z

            v = mul(u)
            w = mul(v)
            a = dot(u, v)
            b = dot(v, v) + dot(w, u)
            t = dot(u, x)
            yield (
                2 if i == j else 1,
                dot(v, x) - a * t,
                dot(w, x) - 2 * a * dot(v, x) + (3 * a * a - b) * t,
            )


def geometry():
    points = [vec(i, j) for i, j in ((0, 0), (1, 0), (0, -1), (2, -3), (-1, 5), (3, 4))]
    assert all(dot(u, u) == 1 for u in points)
    for u, v, x in product(points, repeat=3):
        a, b, c = dot(u, x), dot(v, x), dot(u, v)
        y = list(accel(u, x))
        z = list(accel(v, x))
        assert sum(w * t for w, _, t in y) == -2 * a
        assert sum(w * t * t for w, t, _ in y) == 1 - a * a
        joint = sum(w * t * s for (w, t, _), (_, s, _) in zip(y, z))
        assert joint - (c - a * b) == 2 * (a - c * b) * (b - c * a)


def angles():
    # Independent rational bounds on pi via 16 atan(1/5) - 4 atan(1/239).
    def atan(d, k):
        return sum(Q((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for i in range(k))

    assert Q(PI_LO, S) < 16 * atan(5, 40) - 4 * atan(239, 41)
    assert Q(PI_HI, S) > 16 * atan(5, 41) - 4 * atan(239, 40)
    assert lens(0) == 0 and high(D) >= 7 * F // 24
    assert (F - lens(D)) ** 2 * 2 <= F * F < (F - lens(D) + 2) ** 2 * 2
    # Spot check at c=1/2, where the first arctangent has argument one.
    assert 64 * F < 1000 * lens(D // 4) < 72 * F
    vals = [lens(i * D // 512) for i in range(513)]
    assert all(y > x for x, y in zip(vals, vals[1:]))
    for i in range(16):
        l = i * D // 16
        r = (i + 1) * D // 16
        for m, z in envelopes(l, r):
            assert m >= 0
            for j in range(32 * i, 32 * i + 33):
                s = j * D // 512
                h = high(s) if 100 * l > 42 * D else vals[j]
                assert m * s + z + 4 * D >= min(h, vals[j]) * D


def mutation():
    # Replace the first dual proof by a non-contradictory single upper bound.
    with gzip.open(Path(__file__).with_name("cap.gz"), "rt") as stream:
        prefix = []
        for row in stream:
            if row.startswith("D "):
                break
            prefix.append(row)
    try:
        verify(iter(prefix + ["D 0 1"]))
    except AssertionError:
        return
    raise RuntimeError("mutation accepted")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    geometry()
    angles()
    mutation()
    print("PASS cap arithmetic, deformation identities and corrupt tree rejection")
