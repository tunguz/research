"""Replay all five-Alice cases with a unique repeated, unrestricted-degree direction."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from functools import reduce
import gzip
from importlib.util import spec_from_file_location, module_from_spec
import json
from operator import or_
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import one, many
from one import HERE, need

HEAVY = HERE.parents[1] / "round47" / "heavy"
spec = spec_from_file_location("heavy_replay", HEAVY / "verify.py")
heavy = module_from_spec(spec)
spec.loader.exec_module(heavy)


def compile_cpp(d, src):
    exe = Path(d) / src.parent.name
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-O3", "-std=c++17", src, "-o", exe], check=True
    )
    return exe


def covers(exe, r, n):
    def solve(i):
        out = subprocess.run(
            [exe, str(r), str(i), str(n)], text=True, capture_output=True, check=True
        )
        counts = tuple(map(int, out.stderr.split()))
        lines = out.stdout.splitlines()
        need(len(lines) == counts[-1], "output lines")
        return counts, lines

    with ThreadPoolExecutor(n) as pool:
        data = list(pool.map(solve, range(n)))
    stats = tuple(map(sum, zip(*(x for x, y in data))))
    expected = {
        2: (n * 525120, 175683, 240971853, 1408365, 1118779, 7236984, 17523),
        3: (n * 1581658, 89546, 842900801, 27320975, 6721994, 18686888, 57284),
    }
    need(stats == expected[r], "search totals")
    print("PASS", r, "triples, incidence graphs through covers", stats[1:], flush=True)
    return {line for x, y in data for line in y}


def generate(n):
    with TemporaryDirectory() as d:
        exe = compile_cpp(d, HEAVY / "cover.cpp")
        need(not heavy.enumerate_rows(exe, "A", (5, 8), n), "long cycle")
        yield "one", one.generate(heavy.enumerate_rows(exe, "A", (5, 5), n))
        exe = compile_cpp(d, HERE / "cover.cpp")
        all_games = set()
        for r in (2, 3):
            lines = covers(exe, r, n)
            with ProcessPoolExecutor(n) as pool:
                keys = set(pool.map(many.copied, sorted(lines), chunksize=128))
                for cp in range(2 if r == 2 else 1):
                    subset = sorted(k for k in keys if bool(k[0]) == cp)
                    games = set()
                    counts = Counter()
                    for rows, nums in pool.map(many.certjob, subset, chunksize=16):
                        games.update(rows)
                        counts.update(nums)
                    values = (
                        len(subset),
                        counts["rejected"],
                        counts["direct"],
                        counts["lift"],
                        len(games),
                    )
                    need(
                        values
                        == {
                            (2, 0): (2035, 11104, 7716, 2650, 1465),
                            (2, 1): (1131, 19807, 2927, 824, 445),
                            (3, 0): (5328, 42449, 54399, 9923, 4455),
                        }[r, cp],
                        "extension totals",
                    )
                    print(
                        "PASS",
                        r,
                        "triples,",
                        cp,
                        "larger x inputs, keys, rejected, direct, extended, games",
                        values,
                        flush=True,
                    )
                    all_games.update(games)
        yield "many", all_games


def combine(key):
    """Combine binary tests sharing one side by projecting onto its span."""
    a, g = key
    g = [tuple(h) for h in g]
    while True:
        m = next(
            (
                m
                for h in g
                if len(h) == 2
                for m in h
                if sum(len(t) == 2 and m in t for t in g) > 1
            ),
            None,
        )
        if m is None:
            break
        u = reduce(or_, (q for t in g if len(t) == 2 and m in t for q in t if q != m))
        g = [t for t in g if len(t) != 2 or m not in t] + [tuple(sorted((m, u)))]
    return a, sorted(g)


def check(row):
    key, typ, value, p = row
    if typ.startswith("combined-"):
        key, typ = combine(key), typ[9:]
    return heavy.validate((key, typ, value, p))


def main(n, export):
    for name, keys in generate(n):
        if export:
            (export / (name + ".json")).write_text(json.dumps(sorted(keys)))
        rows = json.loads(gzip.decompress((HERE / (name + ".json.gz")).read_bytes()))
        have = {(tuple(a), tuple(map(tuple, g))) for (a, g), *rest in rows}
        need(len(rows) == len(have) and have == keys, "archive keys")
        with ProcessPoolExecutor(n) as p:
            low = min(p.map(check, rows, chunksize=32))
        print(
            "PASS",
            name,
            "exact loss checks",
            dict(Counter(x[1] for x in rows)),
            "minimum",
            low,
            flush=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 1))
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    main(max(1, args.workers), args.export)
