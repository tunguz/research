"""Exact rational loss inequalities for finite-field zero patterns."""

from collections import Counter
from fractions import Fraction as F
import gzip
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "symmetry25"))
from covers import ALICE, classes, finite

SCALE = 10**9


def slot(setting, outcome):
    x = 1 + 2 * setting
    return ({x: 1}, {x + 1: 1}, {0: 1, x: -1, x + 1: -1})[outcome]


def form(u, v):
    """Nonzero entries of uv^T + vu^T (twice the symmetric Gram functional)."""
    coeff = Counter()
    for i, a in u.items():
        for j, b in v.items():
            coeff[i, j] += a * b
            coeff[j, i] += a * b
    return [(i, j, a) for (i, j), a in coeff.items() if a]


def model(m, n):
    anchor = {0: 1}
    eq = [form(anchor, anchor)]
    rhs = [F(1)]
    for setting in range(m + n):
        for a, b in combinations(range(3), 2):
            eq.append(form(slot(setting, a), slot(setting, b)))
            rhs.append(F(0))
    cross = [
        form(slot(i, a), slot(m + j, b))
        for i in range(m)
        for a in range(3)
        for j in range(n)
        for b in range(3)
    ]
    return eq, rhs, cross


def instances():
    g = finite.Geometry()
    for bob, multiplicity in classes(g):
        m, n = len(ALICE), len(bob)
        zeros = [
            ((i * 3 + a) * n + j) * 3 + b
            for i, k in enumerate(ALICE)
            for a, u in enumerate(g.bases[k])
            for j, l in enumerate(bob)
            for b, v in enumerate(g.bases[l])
            if v in g.neighbours[u]
        ]
        yield "F25-" + ",".join(map(str, bob)), m, n, zeros, multiplicity
    for name, path in (("F9-twist", "zeros.json"), ("F9-unit-twist", "normalized_zeros.json")):
        rows = json.loads((HERE.parent / "finite9/twist" / path).read_text())
        zeros = [((i * 3 + a) * 6 + j) * 3 + b for i, a, j, b in rows]
        yield name, 5, 6, zeros, 1


def positive(matrix):
    """Sylvester's criterion, with fraction-free elimination. No pivot swaps."""
    a = [r[:] for r in matrix]
    old = 1
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, len(a)):
            for j in range(i, len(a)):
                value = a[i][j] * pivot - a[i][k] * a[k][j]
                q, r = divmod(value, old)
                if r:
                    raise ValueError("nonexact Bareiss division")
                a[i][j] = a[j][i] = q
        old = pivot
    return True


def bound(m, n, zeros, proof):
    eq, rhs, cross = model(m, n)
    d = 1 + 2 * (m + n)
    matrix = [[0] * d for _ in range(d)]

    def add(row, weight):
        for i, j, a in row:
            matrix[i][j] += a * weight

    for k in zeros:
        add(cross[k], SCALE)
    dual = proof["equalities"]
    if len(dual) != len(eq) or any(type(y) is not int for y in dual):
        raise ValueError("invalid equality multiplier")
    for row, y in zip(eq, dual):
        add(row, y)
    for k, y in proof["inequalities"]:
        if type(k) is not int or not 0 <= k < len(cross) or type(y) is not int or y <= 0:
            raise ValueError("invalid probability multiplier")
        add(cross[k], -y)
    shift = proof["shift"]
    if type(shift) is not int or shift < 0:
        raise ValueError("invalid diagonal shift")
    for i in range(d):
        matrix[i][i] += 2 * shift
    if not positive(matrix):
        raise ValueError("nonpositive dual matrix")
    lower = (-sum(y * v for y, v in zip(dual, rhs)) - (1 + m + n) * shift) / SCALE
    if lower <= 0:
        raise ValueError("no strict obstruction")
    return lower


def replay(records):
    counts = Counter()
    floors = {}
    for key, m, n, zeros, count in instances():
        value = bound(m, n, zeros, records.pop(key))
        group = f"F25-5x{n}" if key.startswith("F25") else key
        counts[group] += count
        floors[group] = min(value, floors.get(group, value))
    if records:
        raise ValueError("foreign certificate")
    return {
        "certified_patterns": dict(counts),
        "lower_bound_on_total_forbidden_probability": {k: str(v) for k, v in floors.items()},
    }


def main():
    with gzip.open(HERE / "duals.json.gz", "rt") as f:
        receipt = replay(json.load(f))
    if receipt != json.loads((HERE / "results.json").read_text()):
        raise ValueError("incorrect loss receipt")
    print("Dimension-independent loss bounds:", receipt)


if __name__ == "__main__":
    main()
