"""Replay the Bob orientation of Round 47 and recover the full fifth input."""

import argparse
import gzip
import importlib.util
import json
import os
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
HEAVY = HERE.parents[1] / "round47" / "heavy"
sys.path.insert(0, str(HEAVY))
from keys import canonical, need, slots

spec = importlib.util.spec_from_file_location("round47_heavy", HEAVY / "verify.py")
previous = importlib.util.module_from_spec(spec)
spec.loader.exec_module(previous)


def records(workers):
    with TemporaryDirectory() as directory:
        binary = Path(directory) / "cover"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        HEAVY / "cover.cpp", "-o", binary], check=True)
        return previous.enumerate_rows(binary, "B", (5, 5), workers)


def weight(mask):
    return len(list(slots(mask)))


def words(w, labels):
    return [sum(v) for v in product(*(
        tuple(1 << i for i, t in enumerate(w) if t == s) for s in sorted(labels)
    ))]


def recover(w, groups, hub, fixed):
    """One fixed neighbour and two chosen neighbours at input five."""
    need(len(groups) == 5 and all(len(h) == 3 for h in groups), "five triples")
    full = sum(groups, ())
    fifth = [j for j in range(15) if j not in fixed]
    a, b = [j for j in fifth if hub & (1 << j)]
    y, = [j for j in fifth if not hub & (1 << j)]
    need(all(sum(bool(m & (1 << j)) for m in full) == 2 for j in fixed + [y]),
         "saturation of all four fixed inputs and y")

    # An extra answer avoiding x must have up to two neighbours among
    # the columns still at degree one. No outside group can block a word
    # on the fixed labels and such an answer.
    available = [j for j, m in enumerate(full) if weight(m) == 1]
    tests = []
    for W in words(w, set(w[:10])):
        tests.append([sum(1 << i for i in range(k, k + 3) if not (full[i] & W))
                      for k in range(0, 15, 3)])
    for d in range(3):
        for chosen in combinations(available, d):
            if d == 2 and full[chosen[0]] & full[chosen[1]]:
                continue
            extra = sum(1 << i for i in chosen)
            need(any(all(m & ~extra for m in row) for row in tests), "extra answer")

    # Merge all neighbours of x at input five into a single answer, named a.
    # Retain only its incidence to x. Every omitted copy of x is tried.
    keep = fixed + [a, y]
    names = "".join(w[i] for i in keep)

    def small(m):
        return sum(1 << j for j, i in enumerate(keep)
                   if m & (1 << i) and (i != a or m == hub))

    groups2 = [tuple(sorted(set(small(m) for m in h))) for h in groups]
    X = small(hub)
    candidates = words(names, set(names))
    passed = []
    for copies in range(32):
        if any((copies >> i & 1) and hub in h for i, h in enumerate(groups)):
            continue
        restored = tuple(h + (X,) if copies >> i & 1 else h
                         for i, h in enumerate(groups2))
        if all(any(all(W & m for m in h) for h in restored) for W in candidates):
            passed.append(copies)
            yield canonical(names, restored)
    need(passed == [0], "unexpected restoration")


def generate(workers):
    rows = records(workers)
    need(len(rows) == 10274, "distinct records")
    census = Counter()
    games = set()
    cycle = sorted((1 << i) | (1 << (i - i % 5 + (i + 1) % 5)) for i in range(10))
    for w, groups in rows:
        need(sorted(w) == list("000111222333444"), "Alice inputs")
        need(sorted(m for h in groups for m in h if m & 1023) == cycle,
             "missing cycle")
        hub, = [m for h in groups for m in h if weight(m) > 2]
        need(len(set(w[:10])) == 4, "number of fixed Alice inputs")
        fixed = [j for j, t in enumerate(w) if t in w[:10]]
        count = sum(bool(hub & (1 << i)) for i in fixed)
        census[count, weight(hub)] += 1
        if count == 1 and weight(hub) == 3:
            games.update(recover(w, groups, hub, fixed))
    need(census == {(0, 3): 9830, (1, 4): 348, (1, 3): 96}, "Bob profiles")
    need(len(games) == 4, "canonical table count")
    print("PASS  Fixed neighbours and total degree", dict(census), flush=True)
    print("PASS  All extra answers and restorations,", len(games), "whole games")
    return games


def replay(games):
    rows = json.loads(gzip.decompress((HERE / "loss.json.gz").read_bytes()))
    keys = {(tuple(a), tuple(map(tuple, g))) for (a, g), *_ in rows}
    need(keys == games and len(rows) == len(games), "certificate coverage")
    need(all(row[1] == "joint" for row in rows), "wrong certificate type")
    floor = min(previous.validate(row) for row in rows)
    need(floor == Fraction(67261, 1000000), "minimum verified loss")
    print("PASS ", len(rows), "joint certificates, minimum", floor)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--export", type=Path, help="write regenerated games to JSON")
    options = parser.parse_args()
    games = generate(options.workers)
    if options.export:
        options.export.write_text(json.dumps(sorted(games)))
    replay(games)
