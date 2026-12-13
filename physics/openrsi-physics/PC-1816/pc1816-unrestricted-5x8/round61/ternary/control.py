"""The relaxed forbidden-table test alone fails with three selected on each fourth input."""

from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions")

rows = [1538, 145, 292, 2592, 274, 140, 3328, 162, 84, 1121, 777, 2122]
groups = [range(i, i + 3) for i in range(0, 12, 3)]
F = [{j for j in range(12) if w >> j & 1} for w in rows]
T = [{i for i in range(12) if j in F[i]} for j in range(12)]
for table in [F, T]:
    assert all(len(a & b) <= 1 for a, b in combinations(table, 2))
    assert all(len(a.intersection(g)) <= 1 for a in table for g in groups[:3])
    assert all(len(a.intersection(groups[3])) < 3 for a in table)

    def blocked(w):
        hits = set().union(*(table[i] for i in w))
        return any(hits.issuperset(g) for g in groups)

    assert all(blocked(w) for w in product(*groups))
    assert all(any(blocked(t) for t in combinations(w, 3)) for w in product(*groups))
print("PASS smaller Boolean control, 81/81 blocked in both directions")
