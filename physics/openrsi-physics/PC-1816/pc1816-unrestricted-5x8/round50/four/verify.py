"""Two repeated directions and no high directions, with at most four Alice inputs.

Rebuild the projected search, restore whole Bob inputs, account for every
Alice answer and check the integer proofs. See PROOF.md.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from functools import reduce
import gzip
from itertools import combinations, product
import json
from operator import or_
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [
    str(ROOT / "round49" / "ordinary"),
    str(ROOT / "round49"),
    str(ROOT / "round47" / "heavy"),
    str(ROOT / "round44"),
]
from augment import shrink
import keys, loss, consistent

need = keys.need
BB, AB, SAME, OVERLAP, AA = range(5)
NAMES = (
    "Bob/Bob",
    "split",
    "Alice/Alice same",
    "Alice/Alice overlap",
    "Alice/Alice disjoint",
)
# Colourings, assignments of the repeated Bob positions, nodes, projected covers.
EXPECTED = [
    (245271, 27779614, 4442457467, 933),
    (631130, 8184171, 121601232, 15),
    (191122, 191122, 1582818, 0),
    (960492, 960492, 8469674, 0),
    (389515, 389515, 1743786, 989),
]


def union(masks):
    return reduce(or_, masks, 0)


def bits(m):
    while m:
        yield m & -m
        m &= m - 1


def wt(m):
    return bin(m).count("1")


def incidence(line, role):
    """Decode a path/cycle colouring. Each position index denotes a distinct ray."""
    shape, w, x, y, *groups = line.split()
    x, y = int(x), int(y)
    a = []
    h = 0
    for length in map(int, shape[:-1].split(",")):
        size = abs(length)
        need(length < 0 or size >= 3, "short cycle")
        for i in range(size):
            j = i + 1 if length < 0 else (i + 1) % size
            a.append((1 << (h + i)) | (1 << (h + j)))
        h += size + int(length < 0)
    need(len(a) == len(w) == 12 - (role > 0) - (role > 1), "wrong graph size")
    need(wt(x | y) == (role == BB) + (role <= AB) and not x & y, "Bob repetitions")
    if role == AA:
        # Each repeated direction lies in two true triples. Reject an actual
        # Bob position seeing two companions in their common plane.
        used = union(map(int, groups))
        for colors in ("01", "23"):
            private = [v for c, v in zip(w, a) if c in colors]
            if any(u & v & used for u, v in combinations(private, 2)):
                return None
    return role, w, tuple(a), x, y


def first_pass(workers):
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "enumerate"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                HERE / "enumerate.cpp",
                "-o",
                exe,
            ],
            check=True,
        )

        def part(job):
            r, k, n = job
            t = subprocess.run(
                [exe, str(r), str(k), str(n)],
                text=True,
                capture_output=True,
                check=True,
            )
            q, words, games, cases, nodes, covers, leaves = map(int, t.stderr.split())
            lines = t.stdout.splitlines()
            need(
                q == r and words == EXPECTED[r][0] and len(lines) == leaves == covers,
                "projected cover counts",
            )
            return r, (games, cases, nodes, covers), lines

        jobs = [
            (r, i, n)
            for r in range(5)
            for n in [workers if r <= AB else 1]
            for i in range(n)
        ]
        totals = [Counter() for r in range(5)]
        graphs = [set() for r in range(5)]
        with ThreadPoolExecutor(workers) as pool:
            for r, counts, lines in pool.map(part, jobs):
                totals[r].update(dict(enumerate(counts)))
                for line in lines:
                    data = incidence(line, r)
                    if data is not None:
                        graphs[r].add(data)
        for r, t in enumerate(totals):
            got = tuple(t[i] for i in range(4))
            need(got == EXPECTED[r], "enumeration totals")
            print("PASS", NAMES[r], got, "graphs", len(graphs[r]), flush=True)
        need(list(map(len, graphs)) == [298, 11, 0, 0, 12], "projected graphs")
        return sorted(set.union(*graphs))


def selected(w, a):
    """For surviving cases the Alice repeats are x at 0,1 and y at 2,3."""
    groups = [
        [
            v
            for t, v in zip(w, a)
            if t == str(i) or (i < 2 and t == "x") or (i >= 2 and t == "y")
        ]
        for i in range(4)
    ]
    need(all(len(g) == 3 for g in groups), "selected triples")
    return groups


def blocked(word, b):
    return any(not h & ~word for h in b)


def compatible(a, b, x, y):
    # Two true triples containing both repeats would repeat a third ray.
    if x and y and sum(wt(h) == 3 and not (x | y) & ~h for h in b) > 1:
        return False
    for p in (x, y):
        if p:
            private = [h ^ p for h in b if wt(h) == 3 and h & p]
            if len(private) >= 2 and any(wt(v & union(private)) > 1 for v in a):
                return False
    # The same marginal entry cannot have zero terms in one input and one elsewhere.
    for u, v in combinations(a, 2):
        counts = [wt(h & ~(u | v)) for h in b]
        if 0 in counts and 1 in counts:
            return False
    return True


def continue_cover(a, x, y, b, words):
    """Branch on every possible whole input contained in the pivot."""
    if not words:
        yield tuple(sorted(b))
        return
    pivot = min(words, key=lambda t: (wt(t & (x | y)), wt(t), t))
    h = pivot
    while h:
        if wt(h) >= 3:
            taken = h & ~(x | y)
            rest = {v & ~taken for v in words if h & ~v}
            if all(wt(v) >= 3 for v in rest) and compatible(a, b + (h,), x, y):
                yield from continue_cover(a, x, y, b + (h,), rest)
        h = (h - 1) & pivot


def whole(role, w, a, x, y):
    active = union(a)
    for labels in (("01",) if role == AB else ("01", "23") if role == AA else ()):
        private = [v for c, v in zip(w, a) if c in labels]
        for u, v in combinations(private, 2):
            active &= ~(u & v)
    words = {union(t) & active for t in product(*selected(w, a))}
    for b in continue_cover(a, x, y, (), words):
        if any(p and sum(bool(h & p) for h in b) < 2 for p in (x, y)):
            continue
        if role == AB and sum(wt(h) == 3 and bool(h & y) for h in b) < 2:
            continue
        yield b


def trials(w, a, x, y, b, role):
    """Every real omitted answer must give one of these incidence masks."""
    used = union(b)
    spare = union(a) & ~used
    new = 1 << union(a).bit_length()
    singles = sum(p for p in bits(union(a)) if sum(bool(p & v) for v in a) == 1)
    choices = selected(w, a)
    for i in range(2 if role == AB else 0, 4):
        others = {union(t) for t in product(*(choices[:i] + choices[i + 1 :]))}
        misses = {p for p in others if not blocked(p, b)}
        for n in range(3):
            for choice in combinations(bits(singles), n):
                h = sum(choice)
                if any(wt(v & h) > 1 for v in a):
                    continue
                # A swap cannot reduce the number of pairs sharing an opposite neighbour.
                if any(
                    wt(h & union(a[:j] + a[j + 1 :]))
                    < wt(v & union(a[:j] + a[j + 1 :]))
                    for j, v in enumerate(a)
                    if w[j] == str(i)
                ):
                    continue
                u = h | (((1 << (2 - n)) - 1) * new)
                extended = a + (u,)
                if not compatible(extended, b, x, y):
                    continue
                remaining = {
                    (p | u) & (spare | x | y | (u & ~used))
                    for p in misses
                    if not blocked(p | u, b)
                }
                if any(wt(t) < 3 for t in remaining):
                    continue
                if next(continue_cover(extended, x, y, b, remaining), None) is not None:
                    yield i, h, remaining


def game(w, a, x, y, b, extra):
    # Split copies into separate answer labels. At most six extra labels
    # need to be reserved for any mask, by conic reduction before selection.
    names = "000111222333"
    vals = sum(selected(w, a), [])
    tests = []
    for i, h, remaining in extra:
        for _ in range(6 if not h and remaining else 1):
            mark = 1 << len(names)
            names += str(i)
            for t in remaining:
                tests.append((t & union(a), mark))
            vals.append(h)
    col = {p: sum(1 << j for j, v in enumerate(vals) if v & p) for p in bits(union(a))}
    g = [tuple(col[p] for p in bits(h)) for h in b]
    for v, m in tests:
        g.append((m,) + tuple(col[p] for p in bits(v)))
    # Include words involving extras from different inputs.
    for word in product(
        *[[1 << j for j, k in enumerate(names) if k == str(i)] for i in range(4)]
    ):
        z = sum(word)
        need(
            any(all(t & z for t in R) for R in g), "word missed after restoring extras"
        )
    return shrink(names, g)


def canonical(item):
    w, g = item
    if len(w) <= 18:
        return keys.canonical(w, g)
    # For larger labels use input grouping only to avoid factorial tie searches.
    seq = sorted(range(len(w)), key=w.__getitem__)
    return tuple(w.count(k) for k in sorted(set(w))), tuple(
        sorted(
            tuple(
                sorted(sum(1 << i for i, u in enumerate(seq) if c >> u & 1) for c in t)
            )
            for t in g
        )
    )


def restore(data):
    role, w, a, x, y = data
    counts = Counter()
    games = set()
    for b in set(whole(*data)):
        extra = list(trials(w, a, x, y, b, role)) if role != AA else []
        if role == AB:
            need(not extra, "unhandled split extension")
        counts.update(covers=1, extended=int(bool(extra)), trials=len(extra))
        games.add(game(w, a, x, y, b, extra))
    return role, counts, games


def generate(workers):
    graphs = first_pass(workers)
    totals = {r: Counter() for r in (BB, AB, AA)}
    games = {r: set() for r in totals}
    result = set()
    with ProcessPoolExecutor(workers) as pool:
        for r, c, g in pool.map(restore, graphs, chunksize=3):
            totals[r].update(c)
            games[r].update(g)
        for r, c in totals.items():
            keep = set(pool.map(canonical, games[r], chunksize=8))
            got = c["covers"], c["extended"], c["trials"], len(games[r]), len(keep)
            expected = {
                BB: (807, 157, 577, 626, 238),
                AB: (15, 0, 0, 12, 6),
                AA: (23, 0, 0, 15, 4),
            }
            need(got == expected[r], "restored totals")
            print("PASS", NAMES[r], "whole inputs", got, flush=True)
            result.update(keep)
    need(len(result) == 248, "union count")
    return result


def check(row):
    key, kind, value, proof = row
    m = keys.mask(key)
    args = m["alice"], m["bob"], loss.forbidden(m)
    if kind == "consistent":
        need(value is None, "feasibility certificate with a bound")
        consistent.verify(*args, proof)
        return None
    need(kind == "joint", "unknown certificate")
    bound = loss.verify(*args, proof)
    need(str(bound) == value and bound > 0, "joint loss")
    return bound


def verify(expected, workers):
    with gzip.open(HERE / "loss.json.gz", "rt") as stream:
        rows = [json.loads(t) for t in stream]
    got = {(tuple(a), tuple(map(tuple, g))) for (a, g), *rest in rows}
    need(got == expected and len(rows) == len(expected), "certificate keys")
    with ProcessPoolExecutor(workers) as pool:
        low = min(v for v in pool.map(check, rows, chunksize=8) if v is not None)
    print("PASS", Counter(t[1] for t in rows), "least joint loss sum", low, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=min(os.cpu_count() or 1, 6))
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    workers = max(1, args.workers)
    subprocess.run(
        [sys.executable, "-B", ROOT / "round47" / "copies" / "verify.py"], check=True
    )
    expected = generate(workers)
    if args.export:
        args.export.write_text(json.dumps(sorted(expected)))
    verify(expected, workers)
