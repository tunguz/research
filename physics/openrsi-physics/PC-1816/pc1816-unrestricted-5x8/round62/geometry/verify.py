"""Robust three-state obstruction using only integer polynomial comparisons."""

import gzip
import json
import runpy
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[2] / "round61" / "selection"
checker = runpy.run_path(str(ROOT / "verify.py"))["verify"]
den = 1000
edges = list(combinations(range(4), 2))
perms = list(permutations(range(3)))
CUBE = F(1, 8000)
MASS = F(1, 500000)


def vertices():
    # y=3x-1 in integer units 1/den. The free triple is a cut cube.
    for k in range(4):
        a, b, c = (3 * (den + 1) * int(i == k) - den for i in range(3))
        for d, e, f in product((-den, 2 * den), repeat=3):
            if d + e + f <= 3 * den:
                yield (a, b, d, c, e, f)


points = list(vertices())
triples = list(combinations_with_replacement(range(len(points)), 3))
idx = {t: i for i, t in enumerate(triples)}
moves = []
for p in perms:
    perm = (*p, 3)
    mapping = [edges.index(tuple(sorted((perm[a], perm[b])))) for a, b in edges]
    move = [points.index(tuple(v[i] for i in mapping)) for v in points]
    moves.append([idx[tuple(sorted(move[i] for i in t))] for t in triples])

scale = 6 * den**3


@lru_cache(None)
def polar(m):
    # Return all symmetric polarizations, times scale.
    assert len(m) <= 3 and all(k in "012345" for k in m)
    a, b, c = list(map(int, m)) + [6] * (3 - len(m))
    tab = [v + (den,) for v in points]
    return [
        tab[i][a] * (tab[j][b] * tab[k][c] + tab[k][b] * tab[j][c])
        + tab[j][a] * (tab[i][b] * tab[k][c] + tab[k][b] * tab[i][c])
        + tab[k][a] * (tab[i][b] * tab[j][c] + tab[j][b] * tab[i][c])
        for i, j, k in triples
    ]


def loss(data):
    costs = [0] * len(triples)
    weights = {"C": 3, "D": 14, "K": 9}
    for branch, tag, index, rows in data["forms"]:
        if branch != 1 or tag not in weights:
            continue
        assert all(r == 0 for r, m, w in rows)
        basis = [polar(m) for r, m, w in rows]
        for col in zip(*(w for r, m, w in rows)):
            terms = [(x, p) for x, p in zip(col, basis) if x]
            if not terms:
                continue
            v = [0] * len(triples)
            for x, pol in terms:
                v = [a + x * b for a, b in zip(v, pol)]
            costs = [g + weights[tag] * z * z for g, z in zip(costs, v)]
    total = max(sum(costs[perm[t]] for perm in moves) for t in range(len(triples)))
    return F(total, 6 * 24 * (data["scale"] * scale) ** 2)


def main():
    assert (len(points), len(triples)) == (28, 4060)
    # f<=1+1/den forces sqrt(x*y*z)< 7/54 by AM-GM.
    r = F(7, 54)
    assert 27 * r * r > (1 + F(1, den) - 2 * r) ** 3 and 108 * r == 14
    start = F(0)
    for name, h, cost, c in (
        ("low", F("0.004"), 673, F("0.354")),
        ("middle", F("0.01"), 685, F("0.36452")),
        ("high", F("0.017625"), 758, F("0.375")),
    ):
        with gzip.open(ROOT / (name + ".json.gz")) as f:
            data = json.load(f)
        low, high, upper, rank, res = checker(data)
        assert low == start < h <= high
        start = h
        bound = loss(data)
        assert bound < cost
        assert F(1, 3) < c and (4 * c - F(4, 3)) ** 2 > 14 * h / 9
        assert 1 - upper - cost * CUBE > F(2, 1000)
        assert 1 - upper - cost * MASS > max(F(84, 1000), 5 * c**4)
        print(
            "PASS", name, rank, "squares, probability loss per unit margin below", cost
        )
    assert start == F(141, 8000)
    assert 16**2 * 2 <= 23**2
    z = F(1, 16000)
    assert z + 4 * z * z + F(23, 400000) < CUBE
    for z, m in ((F(1, 340), F(0)), (F(1, 700), F(1, 16000))):
        assert z + 4 * z * z + 23 * m < F(3, 1000)
    for margin, div in ((CUBE, 8100), (MASS, 500100)):
        z = F(1, div)
        assert z + 4 * z * z < margin
    print("PASS all triples above 1+1/8000 with probability >0.002")
    print(
        "PASS all triples above 1+1/500000 with probability >0.084 and trace-product sum >5"
    )


if __name__ == "__main__":
    main()
