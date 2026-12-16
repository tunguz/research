"""Check the negative-sign order-three interval calculation. See negative.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "positive_orders")]
import middle
import verify_negative

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled.")

LOW, SPLIT, HIGH = ".03125", ".0390625", ".0427646"
FLAGS = (
    "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
)
MODES = {
    "MIDDLE": ["-DPC3461_THREE_CURVATURE", "-DPC3461_MIDDLE_NEGATIVE"],
    "DIRECT": [],
    "FLAT": ["-DPC3461_THREE_CENTERED"],
    "CENTER": ["-DPC3461_THREE_CENTERED", "-DPC3461_THREE_RADIAL"],
}


def constants():
    # Test the actual binary64 integration endpoints against the disk cutoff.
    m = Q(18, 59)
    p = 2 * m * (1 - m)
    D = p * (1 - 2 * m)
    assert D / (p + D) == Q(23, 82)
    k = 2 * m * p * D
    eps = Q(11, 696200)
    assert k == Q(1803860928, 42180533641)
    assert Q(float(LOW)) == Q(1, 32)
    assert Q(float(SPLIT)) == Q(5, 128)
    assert Q(float(HIGH)) == Q(3081514185994373, 2**56)
    assert Q(float(LOW)) < Q(float(SPLIT)) < k / (1 + eps) < Q(float(HIGH)) < k
    verify_negative.flux()
    middle.constants()
    assert 112 == 128 * Q(7, 8)
    assert Q(0.7421875) == Q(95, 128)
    assert 3 * (1 - Q(95, 128)) < 2 * Q(95, 128) ** 3

    # Exact dyadic splits even for the z interval with radius 33/2.
    # The largest weighted radius bounds the geometric mean from above.
    assert 2 ** (8 + 8 + 6 + 67) < 2 ** (30 * 3)
    assert 129 < 2**8 and 33 < 2**6
    assert 49 * 2 ** (30 + 8 + 1 + 6) < 2**53
    # No step with both endpoint v signs definite can contain two zeros
    # when the length guard passes. Use exp(6/5) > 16/5.
    assert Q(5, 4) ** 2 * 9 > 10
    t = Q(6, 5)
    assert 1 + t + t * t / 2 + t**3 / 6 > Q(16, 5)
    assert 1 / (1 - Q(11, 16)) == Q(16, 5)
    assert [
        ("+" if ((stage + 1) // 2) % 2 == 0 else "-")
        + ("+" if (stage // 2) % 2 == 0 else "-")
        for stage in range(8)
    ] == ["++", "-+", "--", "+-", "++", "-+", "--", "+-"]

    g, q, w, a, b, s, u = sp.symbols("g q w a b s u")
    k = 2 * g * q * (1 - q) * w**2
    v = sp.Matrix(
        [g * (1 - g) * a, q * (1 - q) * b, -w * ((1 - g) * a + (1 - 2 * q) * b) / 2]
    )
    dk = sp.Matrix([sp.diff(k, x) for x in (g, q, w)])
    assert sp.expand(dk.dot(v)) == 0
    assert sp.expand(dk[0] + s * dk[2] - 2 * q * (1 - q) * w * (w + 2 * s * g)) == 0
    assert (
        sp.expand(
            dk[1] + u * dk[2] - 2 * g * w * ((1 - 2 * q) * w + 2 * u * q * (1 - q))
        )
        == 0
    )
    assert sp.expand(dk[2] - 4 * g * q * (1 - q) * w) == 0
    print(
        "PASS order-three overlap, flux, stage sequence, tangent and tilt derivatives"
    )


def records(middle_band=False):
    path = HERE / ("negative_middle.txt" if middle_band else "negative.txt")
    nx = 128 if middle_band else 112
    label = "middle-zero" if middle_band else "flux-selected"
    squares, rows = set(), []
    leaves = tangents = depth = steps = 0
    for row in path.read_text().splitlines():
        mode, result, *args = row.split()
        assert result == "PASS" and mode in MODES
        assert (mode == "MIDDLE") == middle_band
        i, h, j, l, roots, split, bound, escape, stage, cap, hit, level, work = map(
            int, args
        )
        assert 0 <= i < h <= nx and 0 <= j < l <= 128
        panel = {(x, y) for x in range(i, h) for y in range(j, l)}
        assert squares.isdisjoint(panel)
        squares.update(panel)
        assert roots == 56 * len(panel)
        assert min(split, bound, escape, stage, cap, hit, level, work) >= 0
        assert roots + split == bound + escape + stage + cap + hit
        assert work <= 200 * (roots + 2 * split)
        assert level <= {"DIRECT": 43, "CENTER": 68, "FLAT": 68, "MIDDLE": 48}[mode]
        leaves += roots + split
        tangents += hit
        steps += work
        depth = max(depth, level)
        rows.append((work, mode, args))
    assert len(squares) == nx * 128
    print(
        f"PASS {len(squares)} {label} negative-end squares, {leaves} leaves, {tangents} strict tangents, "
        f"{steps} states, depth {depth}",
        flush=True,
    )
    return rows


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="pc-three-negative-") as work:
        exes = {}
        for mode in sorted(set(m for _, m, _ in rows)):
            exes[mode] = Path(work) / mode
            subprocess.run(
                [
                    "clang++",
                    *FLAGS,
                    *MODES[mode],
                    str(HERE / ("middle.cpp" if mode == "MIDDLE" else "negative.cpp")),
                    "-o",
                    str(exes[mode]),
                ],
                check=True,
            )

        def run(row):
            _, mode, args = row
            if mode == "MIDDLE":
                lo, hi = LOW, SPLIT
            else:
                lo, hi = (SPLIT if mode == "FLAT" else LOW), HIGH
            result = subprocess.check_output(
                [str(exes[mode]), "1", *args[:4], lo, hi], text=True
            )
            if result.split() != ["PASS", *args]:
                raise RuntimeError(
                    f"Unexpected subdivision in {mode} {args[:4]}: {result}"
                )

        with ThreadPoolExecutor(jobs) as pool:
            tasks = [pool.submit(run, row) for row in sorted(rows, reverse=True)]
            for i, task in enumerate(as_completed(tasks), 1):
                task.result()
                if i % 100 == 0 or i == len(rows):
                    print(f"Replayed {i}/{len(rows)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only", action="store_true", help="skip adaptive integrations"
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 32
    constants()
    rows = records() + records(True)
    if not args.records_only:
        replay(rows, args.jobs)
