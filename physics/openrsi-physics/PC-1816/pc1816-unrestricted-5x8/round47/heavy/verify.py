"""Regenerate the one-hub covers, all unrestricted fifth inputs, and rational loss proofs."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from fractions import Fraction
import gzip, json, os, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory
from keys import canonical, need, shrink, mask, parse, slots
from lift import projection, universal
from graphs import tasks

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round44"))
import loss


def shapes():
    # Number b of cycles of length 1 mod 3, e excess slots before deletion.
    # t=1 if the hub occurs in the homology witness.
    possible = set()
    for t in (0, 1):
        for e in range(2):
            for b in range(3 + e - t, 1 + (15 + e) // 5):
                possible.add((t, e, b))
    need(possible == {(0, 0, 3), (1, 0, 3), (1, 1, 3), (1, 0, 2)}, "homology budget")
    # Two cycles are possible on these lengths only.
    pairs = {(i, j) for i in range(5, 16, 3) for j in range(i, 16, 3) if i + j <= 15}
    need(pairs == {(5, 5), (5, 8)}, "two-cycle budget")
    # In the tripled search n B inputs and at least four with no hub-only
    # neighbour require 3n <= 10 + 8 + (n-4) + 1 for an A hub.
    need((10 + 8 - 4 + 1) // 2 == 7 and (10 + 10 - 2) // 3 == 6, "outside count")


def enumerate_rows(binary, side, lengths, workers):
    rows = [(s + "\n").encode() for s in tasks(5, side, lengths)]

    def part(i):
        result = subprocess.run(
            [binary, side, "8", str(sum(lengths))],
            check=True,
            capture_output=True,
            input=b"".join(rows[i::workers]),
        )
        return (
            tuple(map(int, result.stderr.split())),
            result.stdout.decode().splitlines(),
        )

    with ThreadPoolExecutor(workers) as pool:
        outputs = list(pool.map(part, range(workers)))
    counts = tuple(map(sum, zip(*(r for r, _ in outputs))))
    expected = {
        ("A", (5, 5)): (614144, 354504465, 40805),
        ("A", (5, 8)): (20304, 7134636, 0),
        ("B", (5, 5)): (252960, 92077778, 13230),
    }
    need(
        counts == expected[side, lengths]
        and counts[0] == len(rows)
        and counts[2] == sum(len(lines) for _, lines in outputs),
        "enumeration totals",
    )
    print("PASS", side, lengths, "graphs, search nodes, covers", counts, flush=True)
    return {parse(line) for _, lines in outputs for line in lines}


def classify(row):
    side, w, g = row
    need(len(w) == 15 and sorted(w) == list("000111222333444"), "bad colours")
    need(len(g) <= 8 and all(0 < x < 32768 for h in g for x in h), "bad B masks")
    # Both cycles are saturated and every group touching one is present.
    cyc = sorted((1 << i) + (1 << (i - i % 5 + (i + 1) % 5)) for i in range(10))
    need(sorted(x for h in g for x in h if x & 1023) == cyc, "missing cycle")
    need(
        all(len(h) == 3 for h in g if any(x & 1023 for x in h)),
        "nonternary cycle group",
    )
    used = set(w[:10])
    if len(used) == 4 and (side == "B" or w[-1] in used):
        return "project", projection(w, g)
    return "direct", canonical(*shrink(w, g))


def regenerate(binary, workers):
    need(not enumerate_rows(binary, "A", (5, 8), workers), "unexpected long covers")
    direct, projections = set(), set()
    with ProcessPoolExecutor(workers) as pool:
        for side in ("A", "B"):
            data = enumerate_rows(binary, side, (5, 5), workers)
            seen = set()
            for typ, key in pool.map(
                classify, ((side, w, g) for w, g in data), chunksize=192
            ):
                (direct if typ == "direct" else seen).add(key)
            print(
                "PASS",
                side,
                len(data),
                "distinct labelled records,",
                len(seen),
                "projections",
                flush=True,
            )
            need(
                (len(data), len(seen))
                == ((29128, 165) if side == "A" else (10274, 314)),
                "projection counts",
            )
            projections.update(seen)
    lift = {x for p in projections for x in universal(p)}
    print(
        "PASS",
        len(projections),
        "combined projections,",
        len(direct),
        "complete games,",
        len(lift),
        "auxiliary games",
        flush=True,
    )
    return {"direct": direct, "lift": lift}


def validate(row):
    key, typ, value, p = row
    m = mask(key)
    f = {"joint": loss.verify, "conditional": loss.verify_conditional}[typ]
    bound = f(m["alice"], m["bob"], loss.forbidden(m), p)
    need(bound > 0 and str(bound) == value, "incorrect loss")
    return bound


def run(workers, export=None):
    shapes()
    with TemporaryDirectory() as d:
        binary = Path(d) / "cover"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                HERE / "cover.cpp",
                "-o",
                binary,
            ],
            check=True,
        )
        target = regenerate(binary, workers)
    for name, keys in target.items():
        if export:
            (export / (name + ".json")).write_text(json.dumps(sorted(keys)))
        rows = json.loads(gzip.decompress((HERE / (name + ".json.gz")).read_bytes()))
        have = {(tuple(a), tuple(map(tuple, g))) for (a, g), *rest in rows}
        need(len(rows) == len(have) and have == keys, "certificate coverage " + name)
        with ProcessPoolExecutor(workers) as pool:
            floor = min(pool.map(validate, rows, chunksize=16))
        stats = Counter(r[1] for r in rows)
        need(
            (stats["joint"], stats["conditional"], floor)
            == {
                "direct": (190, 101, Fraction(1399, 1000000)),
                "lift": (777, 73, Fraction(279, 200000)),
            }[name],
            "proof totals",
        )
        print("PASS", name, dict(stats), "minimum", floor, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 1))
    ap.add_argument(
        "--export",
        type=Path,
        help="also save regenerated keys to an existing directory",
    )
    opt = ap.parse_args()
    run(opt.workers, opt.export)
