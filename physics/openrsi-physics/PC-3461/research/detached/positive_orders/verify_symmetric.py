"""Replay the midpoint proof for reflection-fixed odd orders."""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

from verify_one import check_constants

HERE = Path(__file__).resolve().parent


def overlaps(levels):
    source = (HERE / "symmetric.cpp").read_text()
    values = source.split("constexpr double bounds[] = {")[1].split("};")[0]
    cuts = [Q(float(x)) for x in values.split(",")]
    assert all(x < y for x, y in zip(cuts, cuts[1:]))
    assert len(cuts) >= levels
    for index, threshold in enumerate(cuts[:levels]):
        n = 2 * index + 1
        b = Q(10, 3 * (n + 3) * (n + 4) - 8)
        m = (1 - b) / 3
        K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
        eps = Q(11, 696200) if n == 3 else b**2 / 10**5
        start = Q(5021146473, 130516915360) if n == 1 else K / (1 + eps)
        assert start < threshold < K, (n, threshold)
    # The upper bound on the mode potential gives zero spacing greater than 4/5.
    assert Q(31, 10) ** 2 > 15 * Q(4, 5) ** 2
    assert Q(86, 128) > Q(2, 3)
    print("PASS exact upper-band overlaps and zero-spacing bound")


def small_cap():
    # Bounds on the entire final segment once the tighter guard passes.
    t, G, A, D, H = Q(1, 16), Q(2, 5), Q(1, 10), Q(1, 5), Q(19, 20)
    B = 4 + 4 * G
    assert H == 1 - 2 * t * (6 * G - 2)
    assert t * A / H < Q(.0066)
    assert Q(".375") + t * A / H < G
    assert Q(".05") + t * (2 * A + D) / H < A
    assert Q(".10") + t * B * D / H < D
    assert Q(5, 2) - 43 * t / (2 * H**2) > 1
    rows = (
        t * (8 / H + 12 * t * A / H**2),
        t / 8 * ((6 * A + 2 * 8 + 20) / H + 12 * t * (2 * A + D) / H**2),
        t / 20 * ((16 * D + G * D * 2 + B * 20) / H + 12 * t * B * D / H**2),
    )
    assert max(rows) < Q(".54")
    print("PASS tighter regular-cap tangent inequality")


def audit(rows):
    for level, row in enumerate(rows, 1):
        tag, *data = row.split()
        assert tag == "PASS"
        roots, split, bound, escape, node, cap, hit, depth, steps = map(int, data)
        assert (
            roots == 86 * 128 + ((32**2 - 1) * 28 if level >= 5 else 0)
            and min(split, bound, escape, node, cap, hit, depth, steps) >= 0
        )
        assert depth <= 74 and roots + split == bound + escape + node + cap + hit
        print(
            f"Through n={2*level-1}: {roots+split} leaves, {hit} strict tangent checks",
            flush=True,
        )


def main():
    rows = (HERE / "symmetric.txt").read_text().splitlines()
    orders = [2 * i + 1 for i in range(len(rows))]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=orders[-1], choices=orders)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only", action="store_true", help="skip interval integrations"
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 16
    levels = (args.through + 1) // 2
    check_constants()
    overlaps(levels)
    small_cap()
    audit(rows[:levels])
    if args.records_only:
        return
    with tempfile.TemporaryDirectory(prefix="pc3461-sym-") as folder:
        exe = Path(folder) / "symmetric"
        flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
        subprocess.run(
            ["clang++", *flags, str(HERE / "symmetric.cpp"), "-o", str(exe)], check=True
        )
        result = subprocess.check_output(
            [str(exe), str(args.jobs), str(levels)], text=True
        ).strip()
        print(result)
        if result != rows[levels - 1]:
            raise RuntimeError("Subdivision differs from record, inspect the result")


if __name__ == "__main__":
    main()
