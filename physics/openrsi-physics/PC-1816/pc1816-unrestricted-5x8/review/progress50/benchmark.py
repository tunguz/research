"""Which archived candidates do the new small R,H cases address? Python 3.9+."""

from collections import Counter, defaultdict
import gzip
from itertools import combinations, product
import json
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[2]


def check(ok, why):
    if not ok:
        raise ValueError(why)


def load(path):
    file = ROOT / path
    with gzip.open(file, "rt") if file.suffix == ".gz" else file.open() as f:
        return json.load(f)


def count(rows, reps):
    """Use the specified representatives. Also bound the union using the mask alone."""
    sides = rows, list(zip(*rows))
    r = h = u = 0
    for f, side in enumerate(sides):
        classes = Counter(reps[f])
        for i, j in enumerate(reps[f]):
            check(side[i] == side[j], "incompatible representative")
        for i, n in classes.items():
            high = sum(side[i][j] == "0" for j in set(reps[1 - f])) >= 3
            r += n > 1
            h += high
            u += high or n > 1

    # Different signatures imply distinct rays. Identical signatures need
    # not mean parallel rays, except when two distinct neighbours force it.
    indexes = [[side.index(s) for s in dict.fromkeys(side)] for side in sides]
    adj = [
        {i: [j for j in indexes[1 - f] if side[i][j] == "0"] for i in indexes[f]}
        for f, side in enumerate(sides)
    ]
    mult = [
        {i: side.count(side[i]) for i in indexes[f]} for f, side in enumerate(sides)
    ]
    floor = sum(
        len(n) >= 3 or (len(n) >= 2 and mult[f][i] > 1)
        for f in (0, 1)
        for i, n in adj[f].items()
    )
    # Isolated signature edge with two or more slots at each endpoint.
    # If neither endpoint were repeated there would be a 2 by 2 zero
    # rectangle between distinct rays. These edges are vertex disjoint.
    for i, n in adj[0].items():
        if len(n) == 1 and len(adj[1][n[0]]) == 1:
            floor += min(mult[0][i], mult[1][n[0]]) > 1
    check(floor <= u <= r + h, "count mismatch")
    return r, h, u, floor


def chain_minimum(rows, reps, sizes):
    """Smallest number of whole inputs witnessing the Round 49 chain test."""
    sides = [rows, list(zip(*rows))]
    groups = []
    graph = {}
    for f in (0, 1):
        k = 0
        for n in sizes[f]:
            group = set()
            for i in range(k, k + n):
                if reps[f][i] != i:
                    continue
                adj = {(1 - f, j) for j in set(reps[1 - f]) if sides[f][i][j] == "0"}
                if len(adj) <= 2:
                    group.add((f, i))
                    graph[f, i] = adj
            if not group:
                return 1
            groups.append(group)
            k += n
    for size in range(2, len(groups) + 1):
        for sub in combinations(groups, size):
            vertices = set.union(*sub)
            left = vertices.copy()
            weight = 0
            while left:
                frontier = {left.pop()}
                component = set()
                while frontier:
                    v = frontier.pop()
                    component.add(v)
                    frontier.update(graph[v] & left)
                    left.difference_update(frontier)
                n = len(component)
                if n % 3 == 1 and any(len(graph[v] & vertices) != 2 for v in component):
                    break
                weight += (n + 1) // 3
                if weight >= size:
                    break
            else:
                if weight == size - 1:
                    return size
    return None


def samples():
    groups = defaultdict(list)
    seen = set()
    chain = defaultdict(Counter)
    only = []
    for rnd, src in [(45, "sweep"), (45, "extended"), (46, "hunt")]:
        for run in load(f"round{rnd}/runs/{src}.json.gz")["runs"]:
            for rec in run["records"]:
                m = rec["mask"]
                a, b = tuple(m["alice"]), tuple(m["bob"])
                rows = tuple(map(tuple, m["rows"]))
                seen.add((a, b, rows))
                shape = (len(a), len(b))
                stats = count(rows, rec["representatives"])
                groups[rnd, shape].append(stats)
                chain[rnd, shape][
                    chain_minimum(rows, rec["representatives"], (a, b))
                ] += 1
                if rnd == 46 and shape == (5, 8) and stats[1] == 0:
                    only.append(stats[0])
    print(
        "Round | shape | records | min R+H | median R+H | min union | min signature bound"
    )
    for (rnd, shape), values in sorted(groups.items()):
        sums = [r + h for r, h, _, _ in values]
        print(
            rnd,
            shape,
            len(values),
            min(sums),
            median(sums),
            min(s[2] for s in values),
            min(s[3] for s in values),
        )
    print("Smallest witness size, counts by cohort")
    for key, c in sorted(chain.items()):
        print(key, dict(c))
    vals = sum(groups.values(), [])
    print(
        "records, distinct labelled masks, R+H <= 2, signature bound <= 2",
        len(vals),
        len(seen),
        sum(r + h <= 2 for r, h, _, _ in vals),
        sum(t <= 2 for *_, t in vals),
    )
    print(
        "Round 46, 5x8 H=0, number and R min/median/max",
        len(only),
        min(only),
        median(only),
        max(only),
    )


def inner(v, w, d):
    # Entries a+b*sqrt(d), d=2 for real Peres and -3 for Eisenstein data.
    re = im = 0
    for (a, b), (c, e) in zip(v, w):
        if d < 0:
            b = -b
        re += a * c + d * b * e
        im += a * e + b * c
    return re, im


def parallel(v, w, d):
    # All 2 by 2 minors vanish. Cancel the conjugation in inner.
    def mul(a, b):
        x, y = a
        return inner([(x, -y if d < 0 else y)], [b], d)

    return all(mul(v[i], w[j]) == mul(v[j], w[i]) for i, j in combinations(range(3), 2))


def hesse():
    # Exact form of round8/synth_cont/common_r8.py::build_titov_4x12.
    z, u = (0, 0), (2, 0)
    w = (u, (-1, 1), (-1, -1))
    alice = [[tuple(u if j == i else z for i in range(3)) for j in range(3)]]
    alice.extend([[(u, w[j], w[(b - j) % 3]) for j in range(3)] for b in range(3)])
    sic = []
    for i, j in combinations(range(3), 2):
        for x, y in w:
            v = [z] * 3
            v[i], v[j] = u, (-x, -y)
            sic.append(tuple(v))
    bob = [[v] + [t for t in sic if inner(v, t, -3) == z] for g in alice for v in g]
    check(all(len(g) == 4 for g in bob), "Hesse input")
    return alice, bob


def control(a, b, d):
    flat = [sum(side, []) for side in [a, b]]
    reps = [
        [next(i for i, p in enumerate(side) if parallel(p, v, d)) for v in side]
        for side in flat
    ]
    rows = [
        tuple("0" if inner(u, v, d) == (0, 0) else "1" for v in flat[1])
        for u in flat[0]
    ]

    def inputs(side):
        k = 0
        for g in side:
            yield range(k, k + len(g))
            k += len(g)

    groups = list(inputs(b))
    free = sum(
        all(any(all(rows[i][j] == "1" for i in word) for j in g) for g in groups)
        for word in product(*inputs(a))
    )
    return count(rows, reps)[:3], free


def controls():
    c = load("round43/controls/cabello_rays.json")
    p = load("round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json")
    print(
        "Control | R H union | drop one input: (R H union, surviving words) with frequency"
    )
    for name, a, b, d in [
        ("Cabello", c["alice"], c["bob"], -3),
        ("Hesse", *hesse(), -3),
        ("Real Peres", p["alice_z2"], p["bob_z2"], 2),
    ]:
        counts, free = control(a, b, d)
        check(free == 0, "control is not classically obstructed")
        options = [control(a, b[:i] + b[i + 1 :], d) for i in range(len(b))]
        if len(a) == len(b):
            options.extend(control(b, a[:i] + a[i + 1 :], d) for i in range(len(a)))
        print(name, counts, dict(Counter(options)))


if __name__ == "__main__":
    samples()
    controls()
