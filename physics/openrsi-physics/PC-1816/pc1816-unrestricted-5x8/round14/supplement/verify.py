#!/usr/bin/env python3
"""Replay additional word constraints on the selected residual tiles at depth 28."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
WORDS = HERE.parent / "words"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_tiles(path):
    with path.open() as f:
        magic, n, total = f.readline().split()
        n, total = int(n), int(total)
        require(magic == "H51WORDS1" and 0 < n <= 2000000, "invalid supplement")
        for _ in range(n):
            v = tuple(map(int, f.readline().split()))
            require(len(v) == 9 and all(abs(x) <= 30000 for x in v), "invalid normal")
        tiles = set()
        for line in f:
            sign, depth, a, b, c, d, count, *ids = map(int, line.split())
            k = (sign, a, b, c, d)
            require(
                sign in (1, -1)
                and depth == 16
                and all(0 <= i < 16 for i in k[1:])
                and k not in tiles,
                "invalid or duplicate tile",
            )
            require(
                1 <= count <= 64
                and count == len(ids) == len(set(ids))
                and all(0 <= j < n for j in ids),
                "invalid direction index",
            )
            tiles.add(k)
        require(len(tiles) == total, "incomplete supplemental bank")
        return n, total


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--emit", type=Path)
    p.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1))
    args = p.parse_args()
    require(1 <= args.jobs <= 64, "invalid worker count")
    with TemporaryDirectory() as temp:
        work = Path(temp)
        bank = work / "directions.txt"
        exe = work / "word_bounds"
        output = work / "cells.txt"
        with gzip.open(HERE / "directions.txt.gz", "rb") as src, bank.open("wb") as dest:
            shutil.copyfileobj(src, dest)
        n, total = check_tiles(bank)
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                "-pthread",
                str(WORDS / "word_bounds.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        result = subprocess.check_output(
            [str(exe), str(bank), str(output), "28", str(args.jobs)], text=True
        ).strip()
        receipt = {
            "tiles": total,
            "directions": n,
            "depth": 28,
            "native_result": result,
            "cells_sha256": sha256(output.read_bytes()).hexdigest(),
        }
        require(
            receipt == json.loads((HERE / "receipt.json").read_text()), "supplement replay differs"
        )
        if args.emit:
            shutil.copyfile(output, args.emit)
        print(result, flush=True)


if __name__ == "__main__":
    main()
