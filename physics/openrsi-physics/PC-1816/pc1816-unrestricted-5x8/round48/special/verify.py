"""Exact checks for four inputs and one exceptional direction on either side."""

import gzip
import json
import os
import subprocess
import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round44"))
import loss

# Number of nonempty private configurations, ordinary search nodes,
# and surviving covers grouped by the mask of neighbours of x.
EXPECTED = {
    585: (65685, 131420, 4),
    587: (191964, 157774, 2),
    75: (282257, 835273, 3),
    73: (118338, 1033638, 7),
    11: (121156, 2380868, 0),
    9: (65652, 4268227, 0),
    3: (11835, 3168081, 0),
    1: (6732, 7663669, 0),
}


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def build(directory, name):
    binary = Path(directory) / name
    subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                    HERE / (name + ".cpp"), "-o", binary], check=True)
    return binary


def small(directory):
    out = subprocess.check_output([build(directory, "small")], text=True)
    values = tuple(map(int, out.split()))
    need(values == (31223, 0, 0, 0, 9, 12, 12, 14,
                    1, 361, 357018, 18762969, 43656787, 7099235,
                    310846, 4616, 0, 0, 0, 0), "four-Alice enumeration")
    print("PASS  Alice repetition,", sum(values[8:]), "nodes, no covers", flush=True)


def search(directory):
    masks = {sum(((1 << n) - 1) << (3 * i) for i, n in enumerate(profile))
             for profile in product(range(3), repeat=4)
             if profile == tuple(sorted(profile, reverse=True))
             and max(profile) and profile.count(2) <= 1}
    need(masks == set(EXPECTED), "Alice X profiles")
    r = subprocess.run([build(directory, "search"), *map(str, sorted(masks))],
                       capture_output=True, text=True, check=True)
    rows = [tuple(map(int, line.split())) for line in r.stderr.splitlines()]
    need(len(rows) == len(masks) and {m: v for m, *v in rows}
         == {m: list(v) for m, v in EXPECTED.items()}, "four-Bob enumeration")
    lines = r.stdout.splitlines(keepends=True)
    need(len(lines) == len(set(lines)) == sum(v[2] for v in EXPECTED.values()), "covers")
    print("PASS  Bob repetition,", sum(v[0] for v in EXPECTED.values()),
          "private configurations,", sum(v[1] for v in EXPECTED.values()),
          "nodes,", len(lines), "covers", flush=True)
    return sorted(lines)


def bits(n):
    return [1 << k for k in range(n.bit_length()) if n & (1 << k)]


A = tuple(7 << i for i in range(0, 12, 3))
WORDS = [sum(z) for z in product(*(bits(a) for a in A))]


def whole(line):
    parts = line.split()
    need(len(parts) == 10 and parts[0] == "X" and parts[2:4] == ["t", "3"]
         and parts[7] == "ord", "unexpected survivor")
    x = int(parts[1])
    pairs = [tuple(map(int, p.split(","))) for p in parts[4:7]]
    ordinary = [tuple(map(int, p.split(","))) for p in parts[8:]]
    groups = [(x,) + p for p in pairs] + ordinary
    need(all(len(g) == 3 for g in groups), "slot count")
    slots = (x,) + sum(pairs + ordinary, ())
    need(all(sum(bool(p & u) for p in slots) == 2 for u in bits(4095)),
         "Alice saturation")

    def blocked(g, w):
        return all(u & w for u in g)

    need(all(any(blocked(g, w) for g in groups) for w in WORDS), "invalid cover")
    for i in range(2):
        need(any(not w & x and blocked(ordinary[i], w)
                 and not blocked(ordinary[1-i], w) for w in WORDS), "inessential group")

    # A new Alice direction can touch x and slots of degree one only.
    # The slot indices are x, six private slots, and six ordinary slots.
    available = [i for i, p in enumerate(slots) if not i or len(bits(p)) == 1]
    witnesses = [1 | (3 << i) for i in (1, 3, 5)] + [7 << i for i in (7, 10)]

    def hit(w):
        return sum(1 << i for i, p in enumerate(slots) if w & p)

    for a in A:
        old = {hit(w & ~a) for w in WORDS}
        for k in range(3):
            for s in combinations(available, k):
                if k == 2 and slots[s[0]] & slots[s[1]]:
                    continue  # would create a four-cycle
                if sum(1 <= i <= 6 for i in s) > 1:
                    continue  # cannot hit two private slots
                new = sum(1 << i for i in s)
                need(any(all((b | new) & m != m for m in witnesses) for b in old),
                     "possible extra Alice direction")

    columns = sum(groups, ())
    zeros = {15 * i + j for i in range(12) for j, v in enumerate(columns)
             if v & (1 << i)}
    return (3,) * 4, (3,) * 5, zeros


def replay(lines):
    data = json.loads(gzip.decompress((HERE / "loss.json.gz").read_bytes()))
    records = dict(data)
    need(len(records) == len(data) and sorted(records) == lines, "certificate keys")
    bounds = []
    for line in lines:
        kind, certificate = records[line]
        need(kind == "joint", "certificate type")
        bounds.append(loss.verify(*whole(line), certificate))
    need(min(bounds) == Fraction(63233, 1000000), "minimum loss")
    print("PASS  Whole inputs and", len(bounds), "joint certificates, minimum", min(bounds))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        replay(search(directory))
        small(directory)
