"""Exact three-list inequality and a four-list obstruction after filtering."""

from fractions import Fraction as Q
from itertools import combinations, product, combinations_with_replacement


def check_ranks():
    # Lower bounds on tr(Q_j Q_k) for two projections in dimension two.
    for r in combinations_with_replacement(range(3), 3):
        if r == (1, 1, 1):
            # tr((sum Q_i)^2) >= tr(sum Q_i)^2/2.
            assert 3 * (Q(9, 2) - 3) / 2 - 1 == Q(5, 4)
            continue
        a = [1 + v for v in r]
        y = sum(
            a[i] * (1 + max(0, r[(i + 1) % 3] + r[(i + 2) % 3] - 2)) for i in range(3)
        )
        assert y + 2 - a[0] * a[1] * a[2] > 0


# Eisenstein integers as (a,b) with value a+b*w.
def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def neg(x):
    return tuple(-a for a in x)


def dot(x, y):
    u, v = 0, 0
    for (a, b), z in zip(x, y):
        h, k = mul((a - b, -b), z)
        u += h
        v += k
    return u, v


def norm(x):
    a, b = x
    return a * a - a * b + b * b


def overlap(x, y):
    return Q(norm(dot(x, y)), dot(x, x)[0] * dot(y, y)[0])


def control():
    o = (0, 0)
    e = (1, 0)
    b = (e, o, o)
    frames = [[(e, t, o), (e, neg(t), o), (o, o, e)] for t in (e, (0, 1), (-1, -1))]
    frames.append([(e, o, e), (e, o, neg(e)), (o, e, o)])
    for frame in frames:
        assert all(dot(x, x)[0] > 0 for x in frame)
        assert all(dot(x, y) == o for x, y in combinations(frame, 2))
    kept = [[x for x in f if dot(x, b) != o] for f in frames]
    assert [len(f) for f in kept] == [2] * 4
    for word in product(*kept):
        assert any(
            all(overlap(x, y) == Q(1, 4) for x, y in combinations(tri, 2))
            for tri in combinations(word, 3)
        )
    initial = [f[2] for f in frames[:3]] + [frames[3][0]]
    assert all(
        sum(overlap(x, y) for x, y in combinations(tri, 2)) > 1
        for tri in combinations(initial, 3)
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check_ranks()
    control()
    print(
        "PASS ten projection rank cases, sixteen filtered words and unfiltered control"
    )
