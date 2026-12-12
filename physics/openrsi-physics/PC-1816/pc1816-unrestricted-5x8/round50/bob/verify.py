"""Reproduce the low-degree Bob search at five inputs against at most eight."""

import argparse, gzip, json, subprocess, os, sys
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor
from collections import Counter
from itertools import product
from complete import full, canonical, need

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round49" / "mixed"))
from proofs import check_keys


def profiles():
    from itertools import combinations_with_replacement

    found = set()
    for a in combinations_with_replacement(range(18), 5):
        x, y, z = [sum(i // j % 3 for i in a) for j in (1, 3, 9)]
        if not x + z or not y + z or z > 1 or x + y + 2 * z > 3:
            continue
        b = tuple(sorted(i % 3 * 3 + i // 3 % 3 + i // 9 * 9 for i in a))
        if a <= b:
            found.add("".join(chr(48 + i) for i in a[::-1]))
    return found


ORDER = [
    "40000",
    "90000",
    ":0000",
    "31000",
    "91000",
    "41000",
    "61000",
    "31100",
    "50000",
]
COUNTS = [1, 95, 320, 365, 1627, 13119, 15857, 30372, 35100]


def compile_cpp(tmp, source):
    path = Path(tmp) / source
    subprocess.run(
        [
            os.getenv("CXX", "c++"),
            "-O3",
            "-std=c++17",
            HERE / (source + ".cpp"),
            "-o",
            path,
        ],
        check=True,
    )
    return path


def call(args, data=b""):
    return subprocess.run(
        args, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True
    ).stdout


def projections(tmp, workers, quick):
    need(set(ORDER) == profiles(), "incomplete profiles")
    archive = gzip.decompress((HERE / "graphs.txt.gz").read_bytes())
    need(len(archive.splitlines()) == 50424, "graph count")
    if quick:
        print("Using 50,424 archived incidence graphs", flush=True)
        return archive
    search = compile_cpp(tmp, "search")
    reduce_cpp = compile_cpp(tmp, "reduce")

    def shard(t):
        p, i = t
        return call([search, str(i), "29", p])

    with ThreadPoolExecutor(workers) as pool:
        parts = {}
        todo = list(product(ORDER, range(29)))
        jobs = {k: pool.submit(shard, k) for k in sorted(todo, key=lambda k: k[1])}
        for k in todo:
            parts[k] = jobs[k].result()
    result = []
    for profile, expected in zip(ORDER, COUNTS):
        order = list(range(29))
        if profile != "50000":
            order.sort(key=str)
        data = b"".join(parts[profile, i] for i in order)
        need(len(data.splitlines()) == expected, "projection count " + profile)
        result.append(data)
    raw = call([reduce_cpp], b"".join(result))
    need(raw == archive, "distinct graph list")
    print("PASS projected graphs", sum(COUNTS), len(raw.splitlines()), flush=True)
    return raw


def batches(data, n):
    return [data[i : i + n] for i in range(0, len(data), n)]


def covers(tmp, graphs, workers):
    lift = compile_cpp(tmp, "lift")
    extra = compile_cpp(tmp, "extras")
    with ThreadPoolExecutor(workers) as pool:
        raw = b"".join(
            pool.map(
                lambda rows: call([lift], b"".join(rows)),
                batches(graphs.splitlines(True), 160),
            )
        )
    lines = raw.splitlines(True)
    need(len(lines) == 322422, "whole covers")
    idx = Path(tmp) / "index"
    idx.write_bytes(raw)
    data = call([extra, idx], raw).decode("ascii").splitlines()
    need(len(data) == len(lines), "extra answer records")
    print("PASS whole covers", len(lines), flush=True)
    return data


def tests(rows):
    stats = Counter()
    raw = set()
    for row in rows:
        raw.update(full(row, stats))
    return {canonical(*g) for g in raw}, stats


def verify(args):
    with TemporaryDirectory() as tmp:
        graphs = projections(tmp, args.workers, args.quick)
        rows = covers(tmp, graphs, args.workers)
    tally = Counter()
    keys = set()
    tasks = batches(rows, 64)
    tasks.sort(key=lambda xs: -sum(x.count("-") for x in xs))
    with ProcessPoolExecutor(args.workers) as pool:
        for cases, counts in pool.map(tests, tasks):
            keys.update(cases)
            tally += counts
    print("PASS extended measurements", dict(tally), len(keys), "keys", flush=True)
    need(tally == Counter(nodes=644066, games=507496), "completion counts")
    if args.export:
        args.export.write_text(json.dumps(sorted(keys)))
        return
    check_keys(keys, args.workers, HERE)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--quick", action="store_true")
    p.add_argument("--export", type=Path)
    verify(p.parse_args())
