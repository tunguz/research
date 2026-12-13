"""Check a prescribed-answer obstruction to extracting a private quartet."""

from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertion checks")

spectrum = (11, 11, 14)
alpha = ((-9, 0, 5), (-50, 103, -90), (-515, -1060, -927))
beta = ((12, -13, -29), (3, 5, -1), (158, -75, 99))
gamma = tuple((x, -y, z) for x, y, z in beta)
axes = ((1, 0, 0), (0, 1, 1), (0, -1, 1))
frames = (alpha, beta, gamma, axes)


def dot(v, w, weights=(1, 1, 1)):
    return sum(a * b * c for a, b, c in zip(v, w, weights))


def overlap(v, w):
    return Q(dot(v, w, spectrum) ** 2, dot(v, v, spectrum) * dot(w, w, spectrum))


def eligible(triple):
    a, b, c = (overlap(x, y) for x, y in combinations(triple, 2))
    delta = 1 - a - b - c
    if delta <= 0 or delta**2 <= 4 * a * b * c:
        return False
    # A real orthogonal exclusion basis exists by solving the quadratic.
    assert a * b * c > 0
    x = (1 - a + b - c) / (2 * (1 - c))

    def f(x):
        return (1 - x - a) * (x - b) - c * x * (1 - x)

    assert b < x < 1 - a and f(b) < 0 < f(x) and f(1 - a) < 0
    assert 4 * (1 - c) * f(x) == delta**2 - 4 * a * b * c
    return True


def main():
    u = 3 * sum(Q(v, sum(spectrum)) ** 2 for v in spectrum) - 1
    assert u == Q(1, 72) < Q(141, 8000)
    for frame in frames:
        assert all(dot(a, b) == 0 for a, b in combinations(frame, 2))
        assert (
            sum(Q(dot(a, a, spectrum), sum(spectrum) * dot(a, a)) for a in frame) == 1
        )
        for i, j in product(range(3), repeat=2):
            assert sum(Q(a[i] * a[j], dot(a, a)) for a in frame) == int(i == j)
    for x, y in combinations(frames, 2):
        assert all(0 < overlap(a, b) < 1 for a, b in product(x, y))
    counts = Counter()
    for r in axes:
        for free in product(*frames[:3]):
            cases = [eligible(t) for t in combinations((*free, r), 3)]
            if r == axes[0]:
                assert any(cases)
            counts[r] += int(any(cases))
    assert tuple(counts[r] for r in axes) == (27, 19, 19)
    print(
        "Words with a strictly qualifying triple for each fixed answer:",
        *[counts[r] for r in axes]
    )


if __name__ == "__main__":
    main()
