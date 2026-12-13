"""Measure which ratio rules contribute on the dense, fully specified squares."""

from collections import Counter
import sys

from classify import I, analyze

if not __debug__:
    raise RuntimeError("enable assertions")


def compare(data):
    assert len(set(data)) == len(data) == 6899
    counts = Counter()
    for r in data:
        rows = ["".join("0" if x >> j & 1 else "1" for j in I) for x in r]
        if analyze(rows, kernel=False, triples=False, closure=False)[0]:
            counts["two-term Gram"] += 1
            continue
        full = analyze(rows)[0]
        without_kernel = analyze(rows, kernel=False)[0]
        short = analyze(rows, triples=False, closure=False)[0]
        # This is a comparison on these particular patterns, not an implication
        # between the tests on general supports. See ratios/loop.json.
        assert bool(full) == bool(without_kernel)
        if short:
            assert full and short == "inconsistent phase around a cycle"
            counts["two-term Gram plus double hits"] += 1
        counts[full or "undecided"] += 1
    assert counts == {
        "two-term Gram": 1848,
        "two-term Gram plus double hits": 21,
        "inconsistent phase around a cycle": 2746,
        "strictly aligned sum in gram": 456,
        "strictly aligned sum in triple": 5,
        "undecided": 1844,
    }
    print("PASS same 5,055 exclusions with or without kernel ratios", file=sys.stderr)
    print("PASS two-term test gains 21 from kernel ratios", file=sys.stderr)


if __name__ == "__main__":
    compare([tuple(map(int, line.split())) for line in sys.stdin])
