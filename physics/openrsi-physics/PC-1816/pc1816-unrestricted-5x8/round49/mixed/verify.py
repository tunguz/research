"""Exact replay of the five-input mixed orientation. No numerical solver."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor
from itertools import combinations_with_replacement
from tempfile import TemporaryDirectory
from pathlib import Path
import gzip, json, os, subprocess

from cases import (
    HERE,
    unpack,
    marked,
    restore,
    valid,
    extras,
    project,
    complete,
    construct,
    canonical,
    need,
)
from advanced import reduced
from shrink import simplify
from proofs import check_keys


def run_search(tmp, n, quick):
    cached = [
        (y, tuple(map(tuple, g)))
        for y, g in json.loads(gzip.decompress((HERE / "marked.json.gz").read_bytes()))
    ]
    need(len(cached) == len(set(cached)) == 16579, "archive of mixed projections")
    if quick:
        print("Using archived marked projections, enumeration skipped", flush=True)
        return cached
    exe = tmp / "mixed"
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            HERE / "search.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    sub = [
        str(k) + "".join(map(str, t))
        for k in range(3)
        for t in combinations_with_replacement((1, 2, 3), 4)
        if t.count(1) + (k == 0) <= 1
    ]
    need(len(sub) == 23, "profiles")

    def job(task):
        profile, i = task
        p = subprocess.run(
            [exe, str(i), str(n), profile], text=True, capture_output=True, check=True
        )
        lines = p.stdout.splitlines()
        counts = p.stderr.split()
        need(counts[0] == profile and int(counts[-1]) == len(lines), "incomplete shard")
        return tuple(map(int, counts[1:])), set(lines)

    rows = set()
    stats = []
    with ThreadPoolExecutor(n) as pool:
        for c, t in pool.map(job, [(s, i) for i in range(n) for s in sub]):
            stats.append(c)
            rows.update(t)
    sums = tuple(map(sum, zip(*stats)))
    need(
        sums == (831705 * n, 3812991275, 0, 1144276888, 57111534, 21008916, 1001623),
        "search counts",
    )
    labelled = {unpack(line) for line in rows}
    need(len(labelled) == 61429, "labelled projections")
    print(
        "PASS mixed colorings and cover enumeration",
        831705,
        sums[-1],
        len(labelled),
        flush=True,
    )
    with ProcessPoolExecutor(n) as pool:
        keys = set(pool.map(marked, labelled, chunksize=120))
    need(sorted(keys) == cached, "marked projections")
    print("PASS marked mixed projections", len(keys), flush=True)
    return cached


def restore_and_enlarge(k):
    y, _ = k
    counts = Counter()
    games = set()
    rest = []
    for z in restore(k):
        counts["restored"] += 1
        if not valid(y, z):
            continue
        counts["valid"] += 1
        e = project(y, z, extras(y, z))
        if e is None or not complete(z, e):
            continue
        game = construct(z, e)
        if game:
            counts["direct"] += 1
            games.add(game)
        else:
            counts["residual"] += 1
            rest.append((y, z, e))
    return counts, games, rest


def label(k):
    return canonical(*k)


def label_extra(k):
    w, g = k
    if len(w) <= 19:
        return canonical(w, g)
    return tuple(w.count(str(i)) for i in range(5)), g


def replay(keys, n):
    initial = set()
    rest = []
    counts = Counter()
    with ProcessPoolExecutor(n) as pool:
        for c, a, b in pool.map(restore_and_enlarge, keys, chunksize=24):
            counts.update(c)
            initial.update(a)
            rest.extend(b)
        need(
            counts == dict(restored=81502, valid=58887, direct=52595, residual=4411),
            "restoration",
        )
        need(len(initial) == 17259, "direct prelabels")
        first = set(pool.map(label, initial, chunksize=30))
        need(len(first) == 13157, "direct labels")
        print(
            "PASS mixed restorations",
            dict(counts),
            "direct keys",
            len(first),
            flush=True,
        )
        games = set()
        totals = Counter()
        for a, fails, c in pool.map(reduced, rest, chunksize=12):
            need(not fails, "unresolved extra-answer projection")
            games.update(a)
            totals.update(c)
        need(len(games) == 5365 and totals["nodes"] == 43843, "supplementary tests")
        small = set(pool.map(simplify, games, chunksize=10))
        more = set(pool.map(label_extra, small, chunksize=10))
        need(
            (len(small), len(more), len(first | more)) == (2275, 1444, 14113),
            "final mixed games",
        )
        print(
            "PASS mixed joint enlargement",
            len(games),
            "compressed",
            len(small),
            "new keys",
            len(more - first),
            flush=True,
        )
    return first | more


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--quick", action="store_true", help="use the archived projection enumeration"
    )
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    n = args.workers
    need(n > 0, "worker count")
    with TemporaryDirectory() as tmp:
        keys = run_search(Path(tmp), n, args.quick)
    check_keys(replay(keys, n), n)
