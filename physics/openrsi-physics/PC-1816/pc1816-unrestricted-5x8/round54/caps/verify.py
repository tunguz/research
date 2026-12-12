"""Exact replay of the five-ray bound. No LP solver or floating point."""

from pathlib import Path
import gzip
import sys
from lens import D, F, envelopes

PAIRS = [(i, j) for j in range(5) for i in range(j)]
INDEX = {(i, j): k for k, pair in enumerate(PAIRS, 5) for i, j in (pair, pair[::-1])}
# All coefficients and right sides are scaled to E, even for redundant bounds.
E = D**3 * F * 288**2
W = E // D
V = W // D
U = V // D
L = E // (F * D)


def trim(a, b):
    for _ in range(3):
        for i in range(1, 5):
            b[i] = min(b[i], b[i - 1])
        for i in range(3, -1, -1):
            a[i] = max(a[i], a[i + 1])
        for i in range(5):
            hi = 3 * D - sum(a[:5]) + a[i]
            lo = 3 * D - sum(b[:5]) + b[i]
            b[i] = min(b[i], hi)
            a[i] = max(a[i], lo)
        if any(y < x for x, y in zip(a, b)):
            return False
    return True


def rows(a, b):
    """Yield (rhs, [(index, coefficient), ...]) for inequalities c.x <= rhs.

    The variables consist of weights, squared cosines and lens probabilities.
    """
    for i in range(15):
        yield b[i] * W, [(i, E)]
        if a[i]:
            yield -a[i] * W, [(i, -E)]
    for t in (1, -1):
        yield t * 3 * E, [(i, t * E) for i in range(5)]
    for i in range(1, 5):
        yield 0, [(i, E), (i - 1, -E)]

    # w_i + sum w_j s_ij = 1. Same endpoints give lower bounds for
    # products and opposite endpoints give upper bounds.
    for i in range(5):
        for t in (1, -1):
            for side in (0, 1):
                rhs = t * E
                c = [(i, t * E)]
                for j in range(5):
                    if j == i:
                        continue
                    k = INDEX[i, j]
                    z = (b, a)[side][j]
                    v = (b, a)[side ^ (t < 0)][k]
                    rhs += t * z * v * V
                    c.extend(((k, t * z * W), (j, t * v * W)))
                yield rhs, c

    for k, (i, j) in enumerate(PAIRS, 5):
        # w_e + w_h <= 1 + upper(w_h) * w_e * (1-s_eh).
        for e, h in ((i, j), (j, i)):
            for end in (b, a):
                z, v, u = end[e], end[k], b[h]
                yield E + u * z * v * U, [
                    (e, E - u * (D - v) * V),
                    (h, E),
                    (k, u * z * V),
                ]
        for m, intercept in envelopes(a[k], b[k]):
            yield intercept * L, [(k + 10, E), (k, -m * D * L)]

    for mask in range(1, 32):
        n = bin(mask).count("1")
        if n < 3:
            continue
        edges = [
            k for k, (i, j) in enumerate(PAIRS, 5) if (mask >> i) & (mask >> j) & 1
        ]
        if n == 3:
            # Three disjoint caps already meet the target.
            yield -(E // 288**2), [(k, -E) for k in edges]
        else:
            yield (3 - n) * 7 * (E // 24), [(k + 10, -E) for k in edges]


def contradiction(a, b, proof):
    assert proof and len(proof) % 2 == 0
    model = list(rows(a, b))
    total = [0] * 25
    rhs = 0
    prev = -1
    for i, w in zip(proof[::2], proof[1::2]):
        assert prev < i < len(model) and w > 0
        prev = i
        bound, coeff = model[i]
        rhs += w * bound
        for k, t in coeff:
            total[k] += w * t
    # Minimize the combined left side over this box, using [0,1] for lenses.
    assert rhs * D < sum(
        x * (l if x >= 0 else r) for x, l, r in zip(total, a + [0] * 10, b + [D] * 10)
    )


def verify(lines):
    count = dict(B=0, X=0, D=0)

    def visit(a, b):
        fields = next(lines).split()
        kind = fields[0]
        count[kind] += 1
        good = trim(a, b)
        if kind == "X":
            assert len(fields) == 1 and not good
            return 0
        assert good
        if kind == "D":
            contradiction(a, b, list(map(int, fields[1:])))
            return 0
        assert kind == "B" and len(fields) == 2
        k = int(fields[1])
        assert 0 <= k < 15 and a[k] < b[k] and (a[k] + b[k]) % 2 == 0
        middle = (a[k] + b[k]) // 2
        hi, lo = b.copy(), a.copy()
        hi[k] = lo[k] = middle
        return 1 + max(visit(a, hi), visit(lo, b))

    depth = visit([0] * 15, [D] * 15)
    assert next(lines, None) is None
    return count, depth


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    path = (
        Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("cap.gz")
    )
    with gzip.open(path, "rt", encoding="ascii") as stream:
        print("PASS five-ray bound", verify(stream))
