"""Exhaustive rational vertex checks for ZERO_RANGE.md. Standard library only."""

from fractions import Fraction as F
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions for this proof.")


def active(point):
    """Recompute all incidences and confirm feasibility in homogeneous coordinates."""
    den, *values = point
    assert den > 0
    mask = 0
    for i, u in enumerate(values):
        assert 0 <= u <= den
        if u == 0:
            mask |= 1 << (3 * i)
        if u == den:
            mask |= 1 << (3 * i + 1)
        if i >= 3:
            diff = u - 3 * values[i - 1] + 3 * values[i - 2] - values[i - 3]
            assert diff >= 0
            if not diff:
                mask |= 1 << (3 * i + 2)
    return mask


def grow(previous, n):
    """Extend an (n-1)-coordinate grid, then cut the prism by one half-space."""
    vertices = [
        (p + (p[0] * e,), m | (1 << (3 * n - 3 + e)))
        for p, m in previous
        for e in (0, 1)
    ]
    if n < 4:
        return vertices
    values = [p[-1] - 3 * p[-2] + 3 * p[-3] - p[-4] for p, _ in vertices]
    bit = 1 << (3 * n - 1)
    kept = []
    below, above = [], []
    rows = [0] * (3 * n)
    for i, ((p, m), diff) in enumerate(zip(vertices, values)):
        if diff >= 0:
            kept.append((p, m if diff else m | bit))
        if diff:
            (below if diff < 0 else above).append((1 << i, p, m, diff))
        for j in range(3 * n):
            if m & (1 << j):
                rows[j] |= 1 << i

    # Two vertices are neighbors iff the common active face has no third vertex.
    # Fewer than n-1 shared equalities cannot define an edge in this prism.
    popcount = getattr(int, "bit_count", lambda k: bin(k).count("1"))
    for i, p, m, d in below:
        for j, q, k, e in above:
            common = m & k
            if popcount(common) < n - 1:
                continue
            other = ~(i | j)
            bits = common
            while bits and other:
                low = bits & -bits
                other &= rows[low.bit_length() - 1]
                bits -= low
            if other:
                continue
            raw = tuple(e * x - d * y for x, y in zip(p, q))
            divisor = gcd(*raw)
            kept.append((tuple(x // divisor for x in raw), common | bit))
    return kept


def verify():
    vertices = [((1,), 0)]
    counts = []
    n = 20
    for size in range(1, n + 1):
        vertices = grow(vertices, size)
        assert all(active(p) == m for p, m in vertices)
        assert len(set(p for p, _ in vertices)) == len(vertices)
        counts.append(len(vertices))
    assert counts[-1] == 7474
    print("Vertex counts:", *counts)

    def objective(point, tilt):
        den, *v = point
        variance = F(n * sum(x * x for x in v) - sum(v) ** 2, (den * n) ** 2)
        first = F(sum((2 * i + 1 - n) * x for i, x in enumerate(v)), den * n**2)
        return variance + tilt * first

    for tilt, bound, width in [
        (F(0), F(25, 144), F(9, 250)),
        (F(9, 40), F(29, 200), F(393, 10000)),
    ]:
        top = max(objective(p, tilt) for p, _ in vertices)
        result = top + (1 + tilt / 2) / n**2
        assert result < bound and bound * width**2 <= F(3, 200) ** 2
        print(f"PASS tilt={tilt}, grid maximum={top}, full bound={result} < {bound}")
        print(f"PASS width {width} at nonnegative weighted moment")


if __name__ == "__main__":
    verify()
