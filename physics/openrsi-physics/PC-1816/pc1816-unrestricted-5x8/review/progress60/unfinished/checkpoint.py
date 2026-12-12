"""Check completeness of the saved rows only. The 5 x 8 calculation is incomplete."""

from collections import Counter
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
valid = {
    i
    for i, l in enumerate((root / "gs").read_text().splitlines())
    if l.split()[0] == "15"
}
assert len(valid) == 3004 and 0 in valid
valid.remove(0)  # separate Round 59 enumeration
counts = Counter()
seen = set()
unique = set()
nodes = tests = 0
for fn in sys.argv[1:] or ["first.log", "second.log", "third.log"]:
    n = 0
    for line in (root / fn).read_text().splitlines():
        k, *row = line.split()
        i, *v = map(int, row)
        if k == "end":
            assert n == i
            continue
        assert i in valid - seen
        if k == "w":
            assert len(v) % 3 == 0 and len(v) <= 24
            unique.add((i, tuple(v)))
            counts[i] += 1
        else:
            assert k == "d" and counts[i] == v[3]
            nodes += v[1]
            tests += v[2]
            seen.add(i)
            n += 1
assert set(counts) <= seen
print(len(seen), "completed records,", len(valid - seen), "unresolved diagrams")
print(
    nodes,
    "nodes,",
    tests,
    "terminal tests,",
    sum(counts.values()),
    "returned lists,",
    len(unique),
    "distinct diagram-list pairs",
)
(root / "remaining.txt").write_text("".join("%d\n" % i for i in sorted(valid - seen)))
