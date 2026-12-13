"""A short cycle, two old sign tests and a realizable complex amplitude table."""

from pathlib import Path
import sys
from itertools import combinations, product
from collections import Counter
from propagate import analyze
import json

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[1] / "round63" / "joint"))
from model import Q, equations, dot, conj, norm, mul, I

if not __debug__:
    raise RuntimeError("enable assertions")


def loop():
    rows = json.loads((ROOT / "loop.json").read_text())["rows"]
    # Check each equation of the written proof directly against the partial
    # support, independently of the generic ratio generator and elimination.
    left, right = Counter(), Counter()
    half_turns = 0

    def cell(i, j, transpose):
        return 10 * j + i if transpose else 10 * i + j

    for transpose, i, j, k in [
        (False, 0, 4, 5),
        (False, 1, 6, 4),
        (False, 4, 5, 6),
        (True, 0, 1, 0),
        (True, 5, 0, 2),
        (True, 6, 3, 1),
        (True, 7, 2, 3),
    ]:
        M = list(zip(*rows)) if transpose else rows
        assert j != k and j // 4 == k // 4
        base = 4 * (j // 4)
        for a in range(base, base + 4):
            assert M[i][a] == ("1" if a in (j, k) else "0")
        left[cell(i, j, transpose)] += 1
        right[cell(i, k, transpose)] += 1
        half_turns += 1

    for transpose, i, k, j, l in [
        (False, 0, 1, 0, 4),
        (False, 7, 3, 6, 7),
        (True, 6, 5, 4, 7),
        (True, 5, 7, 2, 7),
    ]:
        M = list(zip(*rows)) if transpose else rows
        assert i != k and j != l
        for a in range(8):
            pair = (M[i][a], M[k][a])
            if a in (j, l):
                assert pair == ("1", "1")
            else:
                assert "0" in pair
        left.update([cell(i, j, transpose), cell(k, l, transpose)])
        right.update([cell(k, j, transpose), cell(i, l, transpose)])
        # Products in the same group cancel. Across groups they agree.
        half_turns += int(j // 4 == l // 4)

    assert left == right and half_turns == 9
    assert (
        analyze(rows, triples=False, closure=False)[0]
        == "inconsistent phase around a cycle"
    )
    assert analyze(rows, kernel=False)[0] is None
    assert analyze(rows)[0]
    for i, j in product(range(8), repeat=2):
        if rows[i][j] != "?":
            smaller = rows.copy()
            smaller[i] = rows[i][:j] + "?" + rows[i][j + 1 :]
            assert not analyze(smaller, triples=False, closure=False)[0]
    for name in ("square", "triangle"):
        old = json.loads(
            (ROOT.parents[1] / "round63" / "joint" / (name + ".json")).read_text()
        )["rows"]
        assert analyze(old, kernel=False, triples=False)[0]
    print(
        "PASS seven double-hit ratios and four common-Gram signs, plus two earlier controls"
    )


def feasible():
    # Apply unitaries fixing the all-ones kernel to both sides of an 8-cycle.
    def unit(w):
        m = sum(a * a for a in w)
        assert sum(w) == 0
        if not m:
            return [[(Q(i == j), Q(0)) for j in range(4)] for i in range(4)]
        return [
            [(int(i == j) - Q(x * y, m), Q(x * y, m)) for j, y in enumerate(w)]
            for i, x in enumerate(w)
        ]

    def stack(ws):
        return [line for v in ws for line in unit(v)]

    A = stack([(0, 0, 0, 0), (1, 1, -1, -1), (1, 2, 3, -6), (1, 2, -4, 1)])
    B = stack([(0, 0, 0, 0), (1, -1, -1, 1), (1, 3, 2, -6), (2, 1, 1, -4)])

    def shift(x):
        return [(x[j][0] - x[j - 1][0], x[j][1] - x[j - 1][1]) for j in range(4)]

    table = [[dot(shift(x), y) for y in B] for x in A]
    rows = ["".join("1" if norm(v) > 0 else "0" for v in line) for line in table]
    d = dict(
        table=[[[str(r), str(t)] for r, t in line] for line in table],
        scale=8,
        d=["1/2"] * 16,
        e=["1/2"] * 16,
        rows=rows,
    )
    K = equations(d, game=False)
    for M in (K, list(zip(*K))):
        for i, j in combinations(I, 2):
            assert norm(dot(M[i], M[j])) < dot(M[i], M[i])[0] * dot(M[j], M[j])[0]
    conflict, stats = analyze(rows)
    assert conflict is None and stats["kernel"] == 14
    assert any(t for row in table for _, t in row)
    print("PASS 16-block rational complex table with", stats["kernel"], "kernel ratios")


if __name__ == "__main__":
    loop()
    feasible()
