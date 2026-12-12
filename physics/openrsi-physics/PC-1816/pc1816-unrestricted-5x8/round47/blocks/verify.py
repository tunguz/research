"""Exact finite tests for a distinguished block with three matched positive cells."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import os, subprocess

HERE = Path(__file__).resolve().parent


def main():
    for m in range(1, 5):
        ordinary = max(
            prod(1 - F(2, 3) ** word.count(j) for j in range(3))
            for word in product(range(3), repeat=m)
        )
        bound = (44 // m - 1) * ordinary + F(m - 1, 9)
        if bound >= 1:
            raise ValueError("small shape")
        print("PASS", m, "inputs, upper bound", bound, flush=True)
    rows = [tuple(map(int, l.split())) for l in (HERE / "counts.txt").read_text().splitlines()]
    if len(rows) != 14 or {r[:4] for r in rows} != {
        (m, 11 - m, a, d - a) for m in (4, 5) for d in (2, 3) for a in range(d + 1)
    }:
        raise ValueError("incomplete coverage")
    with TemporaryDirectory() as directory:
        binary = Path(directory) / "mixed"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        HERE / "mixed.cpp", "-o", binary], check=True)

        def check(row):
            m, n, a, b = row[:4]
            result = subprocess.check_output([binary, str(m), str(a), str(a+b)], text=True)
            if tuple(map(int, result.split())) != row or (a+b == 2 and any(row[-3:])):
                raise ValueError("unexpected counts " + result)

        with ThreadPoolExecutor(min(14, int(os.environ.get("WORKERS", "12")))) as pool:
            list(pool.map(check, rows))
    for m in (4, 5):
        print("PASS", (m+1, 12-m), "arrays, hard arrays, search nodes, covers, restorations, tests",
              tuple(sum(r[k] for r in rows if r[0] == m) for k in range(4, 10)))


if __name__ == "__main__":
    main()
