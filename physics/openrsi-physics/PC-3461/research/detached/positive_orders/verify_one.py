"""Replay the order-one angular interval proof. See README.md."""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def check_constants():
    # Angular overlap and the exact seed.
    m = Q(7, 26)
    K1 = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    low1 = K1 * (1 - Q(3, 500) * Q(5, 26) ** 2)
    assert low1 == Q(5021146473, 130516915360) < Q(0.038472) < K1
    # Cauchy disks and derivative radii, including the wider second disk.
    for n, R, b, dx, a, d, bits, g in (
        (12, Q(3, 4), Q(1, 128), Q(1, 32), 1, 2, 34, Q(".55")),
        (22, Q(5, 4), Q(1, 256), Q(1, 256), 7, 52, 32, Q("1.02")),
    ):
        if n == 12:
            assert Q(0.51) + dx < g and Q(0.7) + dx < a and Q(1.8) + dx < d
        else:
            assert Q(1.01) + dx < g and 6 + 20 * dx < a and 51 + 80 * dx < d
        C = 6 * R + 2
        B = 1 / (1 - 2 * C * b)
        M = (8, 8 * C + 2 * d, 4 * C + 10 * R, 20 + 30 * C * b)
        L = (
            8,
            8 * (C + 6 * R) + 2 * d,
            4 * (C + 6 * R) + 20 * R,
            20 + 30 * (C + 6 * R) * b,
        )
        W = (R, 8, 2, 10)
        start = (g, a, 1, 0)
        for j, length in enumerate((b, b, b, Q(1, 3))):
            assert start[j] + length * B * M[j] < W[j]
            assert length * (B * L[j] + 12 * R * b * B**2 * M[j]) < W[j]
        ratio = Q(1, 1024) / b
        assert d * max(W) * ratio ** (n + 1) / (1 - ratio) < Q(1, 2**bits)

    # A step cannot skip the outgoing r=-32 section. On each short interval
    # use the smaller arctan lower bound and larger duration upper bound.
    for i in range(7010):
        y = Q(i, 1000)
        x = 2 / (3 + y + Q(1, 1000))
        assert x - x**3 / 3 - Q(1, 16) > Q(".421") / (Q(".839") + Q(".599") * y)

    # z intervals and the largest possible input-coordinate shift.
    cuts = [-1] + [Q(i, 32) for i in range(49)]
    cuts += [Q(3 + i, 2) for i in range(1, 6)] + [16, 49]
    assert len(cuts) == 57 and all(a < b for a, b in zip(cuts, cuts[1:]))
    assert 2 * 128 * Q(1, 256) == 1
    print("PASS seed overlap, initial disks, Cauchy bounds, step bounds and z cover")


def check_records(path, g_limit=128, q_limit=128):
    covered = set()
    rows = []
    leaves = tangents = steps = depth = 0
    for row in path.read_text().splitlines():
        label, *numbers = row.split()
        assert label == "PASS"
        g, h, q, r, roots, split, bound, escape, node, cap, hit, level, work = map(
            int, numbers
        )
        assert 0 <= g < h <= g_limit and 0 <= q < r <= q_limit
        cells = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert covered.isdisjoint(cells)
        covered.update(cells)
        assert roots == 56 * len(cells)
        assert min(split, bound, escape, node, cap, hit, level, work) >= 0
        assert level <= 43 and roots + split == bound + escape + node + cap + hit
        leaves += roots + split
        tangents += hit
        steps += work
        depth = max(depth, level)
        rows.append((numbers[:4], row))
    assert len(covered) == g_limit * q_limit
    print(
        "PASS",
        path.name,
        len(covered),
        "squares,",
        leaves,
        "leaves,",
        tangents,
        "tangent tests,",
        steps,
        "states, maximum depth",
        depth,
        flush=True,
    )
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only",
        action="store_true",
        help="check constants and tiling only, skip interval recomputation",
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 16
    check_constants()
    bands = [
        ("upper.txt", ".0234375", ".038472"),
        ("middle.txt", ".015625", ".0234375"),
        ("lower.txt", ".0078125", ".015625"),
        ("eighth.txt", ".00390625", ".0078125"),
    ]
    assert Q(float(bands[0][2])) > Q(5021146473, 130516915360)
    for first, second in zip(bands, bands[1:]):
        assert Q(float(first[1])) == Q(float(second[2]))
    assert Q(float(bands[-1][1])) == Q(1, 256)
    with tempfile.TemporaryDirectory(prefix="pc3461-one-") as folder:
        exe = Path(folder) / "one"
        if not args.records_only:
            flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
            subprocess.run(
                ["clang++", *flags, str(HERE / "one.cpp"), "-o", str(exe)], check=True
            )
        for name, low, high in bands:
            rows = check_records(HERE / name)
            if args.records_only:
                continue
            for inputs, expected in rows:
                result = subprocess.check_output(
                    [str(exe), str(args.jobs), *inputs, low, high], text=True
                ).strip()
                print(result, flush=True)
                if result != expected:
                    raise RuntimeError(
                        "Subdivision differs from the record, inspect the result"
                    )


if __name__ == "__main__":
    main()
