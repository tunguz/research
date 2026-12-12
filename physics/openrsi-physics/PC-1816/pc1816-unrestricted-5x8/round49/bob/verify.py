"""Regenerate the two-column search and replay every enlarged game."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from fractions import Fraction
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from recover import HERE, check
from keys import need, mask

sys.path.insert(0, str(HERE.parents[1] / "round44"))
import loss

EXPECTED = [
    (1206, 1206, 460836, 8),
    (67765, 65523, 24482976, 15),
    (115777560, 106239275, 772429838, 2713),
]


def regenerate(exe, n, quick):
    archived = gzip.decompress((HERE / "graphs.txt.gz").read_bytes()).decode().splitlines()
    need(len(archived) == len(set(archived)) == 2736, "projection count")
    if quick:
        print("First pass skipped, using archived projections", flush=True)
        return archived

    def job(task):
        i, total, h = task
        result = subprocess.run(
            [exe, str(i), str(total), str(h)], text=True, capture_output=True, check=True
        )
        stats = tuple(map(int, result.stderr.split()))
        rows = result.stdout.splitlines()
        need(len(rows) == stats[-1], "shard output")
        return stats, rows

    lines = []
    with ThreadPoolExecutor(n) as pool:
        for h in (0, 1, 2):
            shards = 1 if h == 0 else 4 * n
            jobs = [(i, shards, h) for i in range(shards)]
            parts, covers = zip(*pool.map(job, jobs))
            totals = tuple(map(sum, zip(*parts)))
            need(totals == EXPECTED[h], "projection statistics")
            print("PASS", h, "high columns, colourings, accepted, nodes, graphs", totals, flush=True)
            for rows in covers:
                lines.extend(rows)
    need(sorted(lines) == archived, "projection list")
    return archived


def complete(exe, graphs, n):
    p = subprocess.run([exe, "lift"], capture_output=True, check=True, text=True,
                       input="".join(row + "\n" for row in graphs))
    lines = p.stdout.splitlines()
    need(list(map(int, p.stderr.split())) == [0, 2736, 1704934, 21188], "lift totals")
    counts = Counter(len(s.split(":")[1].split()) for s in lines)
    need(counts == {4: 2103, 5: 19085}, "whole covers")
    with ProcessPoolExecutor(n) as pool:
        keys = set(pool.map(check, lines, chunksize=64))
    need(len(keys) == 3066, "enlarged keys")
    print("PASS full covers by Bob input count", dict(counts),
          "after all extra Alice answers", len(keys), "keys", flush=True)
    return keys


def verify(row):
    key, typ, val, proof = row
    m = mask(key)
    method = {"joint": loss.verify, "conditional": loss.verify_conditional}[typ]
    bound = method(m["alice"], m["bob"], loss.forbidden(m), proof)
    need(bound == Fraction(val) and bound > 0, "loss bound")
    return bound


def main(n, quick, output):
    need(n >= 1, "worker count")
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "search"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        HERE / "search.cpp", "-o", exe], check=True)
        keys = complete(exe, regenerate(exe, n, quick), n)
    if output:
        output.write_text(json.dumps(sorted(keys)))
    with gzip.open(HERE / "loss.jsonl.gz", "rt") as f:
        rows = [json.loads(s) for s in f]
    got = {(tuple(a), tuple(map(tuple, g))) for (a, g), *rest in rows}
    need(len(rows) == len(keys) and got == keys, "archive keys")
    with ProcessPoolExecutor(n) as pool:
        floor = min(pool.map(verify, rows, chunksize=32))
    counts = Counter(row[1] for row in rows)
    need(counts == {"joint": 2975, "conditional": 91} and
         floor == Fraction(63, 250000), "loss statistics")
    print("PASS integer certificates", dict(counts), "minimum", floor)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 1))
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    main(args.workers, args.quick, args.export)

