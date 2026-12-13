"""Compare double-hit ratios and propagate reality in a pair of frames per side."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ratios"))
from propagate import analyze

if not __debug__:
    raise RuntimeError("enable assertions")

I = range(8)
bits = [bin(x).count("1") for x in range(256)]
sets = [[i for i in I if x >> i & 1] for x in range(256)]
seeds = [x for x in range(256) if bits[x] == 4]


def transpose(rows):
    return tuple(sum(1 << i for i in I if rows[i] >> j & 1) for j in I)


def forced_real(rows):
    sides = (rows, transpose(rows))

    def independent(a, vertices):
        # A line through exactly two of the three points excludes dependence.
        return any(bits[r & vertices] == 2 for r in sides[1 - a])

    def close(which, seed):
        known = [0, 0]
        known[which] = seed
        while True:
            old = known[:]
            for a, M in enumerate(sides):
                other = known[1 - a]
                for i, r in enumerate(M):
                    if bits[r & other] >= 2:
                        known[a] |= 1 << i
                missing = sets[255 ^ known[a]]
                if len(missing) <= 1:
                    known[a] = 255
                elif len(missing) == 2:
                    i, j = missing
                    if (M[i] ^ M[j]) & other:
                        known[a] = 255
                elif len(missing) == 3:
                    neighbors = [M[i] & other for i in missing]
                    if not all(neighbors):
                        continue
                    span = neighbors[0] | neighbors[1] | neighbors[2]
                    if bits[span] <= 2 or independent(1 - a, span):
                        for i, r in zip(missing, neighbors):
                            if neighbors.count(r) == 1:
                                known[a] |= 1 << i
            if known == old:
                return known == [255, 255]

    for a in range(2):
        for seed in seeds:
            if all(independent(a, seed ^ (1 << i)) for i in sets[seed]) and close(
                a, seed
            ):
                return True
    return False


def classify(r):
    rows = ["".join("0" if x >> j & 1 else "1" for j in I) for x in r]
    if analyze(rows, kernel=False, triples=False, closure=False)[0]:
        return "Gram"
    if analyze(rows, triples=False)[0]:
        return "kernel"
    if analyze(rows)[0]:
        return "propagation"
    if forced_real(r):
        return "real"
    return "extension"


if __name__ == "__main__":
    data = [tuple(map(int, x.split())) for x in sys.stdin]
    assert len(set(data)) == len(data) == 6899
    stats = Counter()
    left = []
    for r in data:
        assert len(r) == 8
        weight = sum(bits[x] for x in r)
        reason = classify(r)
        stats[weight, reason] += 1
        if reason == "extension":
            left.append(r)
    print(sorted(stats.items()), file=sys.stderr)
    assert sum(v for (w, k), v in stats.items() if w == 23) == 124
    assert sum(v for (w, k), v in stats.items() if w == 22) == 6775
    assert len(left) == 12
    for r in sorted(left, reverse=True):
        print(*r)
