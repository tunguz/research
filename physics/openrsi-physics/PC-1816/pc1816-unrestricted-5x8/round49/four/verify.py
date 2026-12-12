"""Exact replay of two high-degree directions at four inputs against any finite side."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import gzip
from itertools import combinations, product
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from graphs import tasks

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round47" / "heavy"))
sys.path.insert(0, str(HERE.parents[1] / "round44"))
from keys import canonical, mask, need, parse, shrink
import loss

# Labelled graphs, cover nodes, terminal covers, survivors of the spanning test.
EXPECTED = {
    ("BB", 5): (235060, 5364801, 500, 0),
    ("BB", 8): (0, 0, 0, 0),
    ("AB", 5): (1235000, 61879483, 11135, 84),
    ("AB", 8): (11110, 447605, 0, 0),
    ("AA", 5): (675620, 79210394, 3, 3),
    ("AA", 8): (13696, 741182, 0, 0),
    ("SS", 5): (195360, 38368784, 0, 0),
    ("SS", 8): (3216, 270616, 0, 0),
}


def weight(x):
    return bin(x).count("1")


def certify(side, line, counts):
    w, groups = parse(line)
    columns = sum(groups, ())
    lists = [[1 << i for i, c in enumerate(w) if c == k] for k in "0123"]
    need(len(w) == 12 and all(len(row) == 3 for row in lists), "Alice sizes")
    need(all(0 < c < 4096 for c in columns), "column")
    if any(sum(row) & ~c == 0 for row in lists for c in columns):
        return None
    need(side in ("AA", "AB"), "unexpected side")
    ordinary = 10 if side == "AA" else 11
    hubs = [1 << i for i in range(ordinary, 12)]
    need(all(len(g) == 3 for g in groups), "large Bob group in survivor")
    need(all(sum(t >> i & 1 for t in columns) == 2 for i in range(ordinary)),
         "unsaturated ordinary Alice ray")
    for g in groups:
        # Any duplicated private mask must have two actual representatives.
        need(len(set(g) & set(hubs)) <= 1, "mixed private singleton labels")
        need(all(c in hubs for c in g if weight(c) == 1), "ordinary singleton")
    high = [i for i, c in enumerate(columns) if weight(c) > 2]
    need(len(high) == side.count("B"), "Bob high-degree count")
    masks = [7 << (3 * j) for j in range(len(groups))]

    def hit(word):
        return sum(1 << j for j, t in enumerate(columns) if word & t)

    def blocked(hits):
        return any(t & ~hits == 0 for t in masks)

    need(all(blocked(hit(sum(v))) for v in product(*lists)), "unblocked word")

    # Every bit in orth[x] corresponds to a direction perpendicular to Gx.
    orth = {
        x: sum(1 << i for i in range(12) if blocked(hit(x | (1 << i))))
        for x in hubs
    }
    first = orth[2048]
    second = orth[1024] if side == "AA" else columns[high[0]]
    need(first & second, "missing known common perpendicular")
    if side == "AB":
        need(first & ~second, "parallelism not excluded")

    # One hypothetical extra answer is enough. Allow it to hit any two
    # unsaturated representatives that do not already share a neighbour.
    available = [i for i, c in enumerate(columns) if weight(c) != 2]
    for i in range(4):
        words = [sum(v) for v in product(*(lists[:i] + lists[i + 1:]))]
        for n in range(3):
            for choice in combinations(available, n):
                if n == 2 and columns[choice[0]] & columns[choice[1]]:
                    continue
                extra = sum(1 << j for j in choice)
                forced = set()
                for v in words:
                    if blocked(hit(v) | extra):
                        continue
                    selected = [x for x in hubs if x & v]
                    if not selected:
                        counts[side, "no new group"] += 1
                        break
                    if len(selected) == 1:
                        forced.add(selected[0])
                else:
                    need(2048 in forced, "first orthogonality not forced")
                    if side == "AA":
                        need(1024 in forced, "second orthogonality not forced")
                    else:
                        need(high[0] in choice, "missing hit on Bob high column")
                    counts[side, "duplicate ray"] += 1
    return canonical(*shrink(w, groups))


def regenerate(workers):
    with TemporaryDirectory() as d:
        binary = Path(d) / "cover"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        HERE / "cover.cpp", "-o", binary], check=True)

        def worker(task):
            side, cycle = task
            data = "".join(tasks(side, cycle))
            out = subprocess.run([binary, str(2 - side.count("B"))], input=data,
                                 capture_output=True, check=True, text=True)
            stats = tuple(map(int, out.stderr.split()))
            lines = out.stdout.splitlines()
            need(stats[0] == data.count("\n") and stats[2] == len(lines), "search I/O")
            counts = Counter()
            keys = [certify(side, t, counts) for t in lines]
            keys = [k for k in keys if k is not None]
            need(stats + (len(keys),) == EXPECTED[task], "enumeration count")
            return set(keys), counts

        keys = set()
        checks = Counter()
        with ThreadPoolExecutor(workers) as pool:
            for task, (found, stats) in zip(EXPECTED, pool.map(worker, EXPECTED)):
                keys.update(found)
                checks.update(stats)
                print("PASS", *task, *EXPECTED[task], flush=True)
    need(len(keys) == 8, "quantum games")
    need(checks == {
        ("AB", "no new group"): 540, ("AB", "duplicate ray"): 132,
        ("AA", "no new group"): 63, ("AA", "duplicate ray"): 21,
    }, "extension counts")
    print("PASS extra-answer checks", dict(checks), flush=True)
    return keys


def verify(keys):
    rows = json.loads(gzip.decompress((HERE / "loss.json.gz").read_bytes()))
    have = {(tuple(a), tuple(map(tuple, g))) for (a, g), *rest in rows}
    need(len(rows) == len(have) and have == keys, "archive keys")
    bounds = []
    for key, kind, value, record in rows:
        need(kind == "joint", "proof type")
        m = mask(key)
        got = loss.verify(m["alice"], m["bob"], loss.forbidden(m), record)
        need(got == Fraction(value), "claimed bound")
        bounds.append(got)
    need(min(bounds) == Fraction(201249, 1000000), "least bound")
    print("PASS", len(bounds), "joint loss certificates, minimum", min(bounds))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--workers", default=min(6, os.cpu_count() or 1), type=int)
    p.add_argument("--export", type=Path)
    args = p.parse_args()
    need(args.workers >= 1, "worker count")
    games = regenerate(args.workers)
    if args.export:
        args.export.write_text(json.dumps(sorted(games)))
    verify(games)

