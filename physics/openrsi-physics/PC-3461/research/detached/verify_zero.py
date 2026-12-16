"""Replay order-zero connectivity checks or audit the saved subdivisions only.

See ../../ORDER_ZERO_CONNECTIVITY.md for the analytic dependencies.
"""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import zero_cone
import zero_slope_cone

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def record(name):
    return (HERE / f"zero_{name}_replay.txt").read_text()


def panels(name):
    lines = record(name).splitlines()
    assert lines[0].split() == (
        "g0 g1 q0 q1 boxes splits bounds G v cap tangent depth checks".split()
    )
    cells = set()
    leaf = hits = 0
    bracket = False
    for row in lines[1:]:
        if row.startswith("radial"):
            assert name == "divided"
            continue
        if row.startswith("strict exclusions"):
            assert name == "divided" and not bracket
            bracket = True
            continue
        assert row.startswith("PASS ")
        g, h, q, r, roots, split, bound, escape, node, cap, hit, depth, steps = map(
            int, row.split()[1:]
        )
        assert min(bound, escape, node, cap, hit, split, depth, steps) >= 0
        assert roots + split == bound + escape + node + cap + hit
        assert 0 <= g < h <= 64 and 0 <= q < r <= 86
        if bracket:
            assert bracket is True
            assert (g, h, q, r, roots, hit) == (0, 1, 44, 62, 18 * 51, 0)
            assert roots + split == 6084
            bracket = "finished"
            continue
        assert roots == (h - g) * (r - q) * 54
        new = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert cells.isdisjoint(new)
        cells.update(new)
        leaf += roots + split
        hits += hit
    assert (bracket == "finished") == (name == "divided")
    assert cells == {
        (i, j) for i in range(64) for j in range(86) if i > 0 or not 44 <= j < 58
    }
    print(name, len(cells), "unit squares,", leaf, "leaves,", hits, "tangent tests")
    return leaf, hits


def exp_bounds(x, n=20):
    """For x >= 0, sum to degree n and majorize the tail by a geometric sum."""
    assert 0 <= x < n + 2 and isinstance(x, Q)
    term = total = Q(1)
    for k in range(1, n + 1):
        term *= x / k
        total += term
    return total, total + term * x / (n + 1) / (1 - x / (n + 2))


def constants():
    # Disk self-map, contraction and Taylor remainders in zero_interval.md.
    for n, rho, scale, a, d, bits in (
        (12, Q(1, 128), 32, 1, 2, 34),
        (22, Q(1, 256), 256, 7, 52, 32),
    ):
        assert Q(.51) + Q(1, scale) < Q(".55")
        assert (Q(.7) if n == 12 else 6) + Q(1 if n == 12 else 20, scale) < a
        assert (Q(1.8) if n == 12 else 51) + Q(1 if n == 12 else 80, scale) < d
        inv = 1 / (1 - 13 * rho)
        size = (8, 52 + 2 * d, Q("33.5"), 20 + 195 * rho)
        lip = (8, 88 + 2 * d, 59, 20 + 330 * rho)
        weights = (Q(3, 4), 8, 2, 10)
        start = (Q(".55"), a, 1, 0)
        for i, step in enumerate((rho, rho, rho, Q(1, 3))):
            assert start[i] + step * inv * size[i] < weights[i]
            assert step * (inv * lip[i] + 9 * rho * inv**2 * size[i]) < weights[i]
        r = Q(1, 1024) / rho
        assert 10 * d * r ** (n + 1) / (1 - r) < Q(1, 2**bits)

    # Regular cap, both ranges of G, and three weighted rows at contact.
    assert 3 * exp_bounds(Q(10, 16))[1] < Q("5.61")
    assert (2 + Q("5.61") / 8) * exp_bounds(Q(8, 16))[1] < Q("4.5")
    for alpha, lower_H in ((Q(5, 2), Q(7, 8)), (3, Q(1, 2))):
        assert alpha - Q(43, 16 * 12) / lower_H**2 > 2
    assert max(Q(59, 32), Q(230, 128), Q(542, 320)) < Q("1.85")
    # After clearing denominators the difference is concave in y.
    for y in (Q(0), Q("7.01")):
        assert Q(18, 13) * (1 / (y + 3) - Q(1, 32)) > Q(".321") / (
            Q(".83") + Q(".59") * y
        )

    # High rising warp exclusion in zero_peak.md.
    assert Q("2.8284")**2 < 8 < Q("2.829")**2
    assert 6 * Q(".98") - 2 - Q("2.78")**2 / 2 > 0
    u = Q(".18")
    assert 1 / (2 * Q("2.78")) < u
    assert Q("7.0725") * u - Q(".98") - 10 * u**2 < -Q(".03")
    assert Q("7.0725") - 20 * u >= Q("3.47")
    assert Q("2.829") - Q(".98") / u < -Q("2.6")
    assert Q(".008") * (exp_bounds(Q("2.1225"))[1] - 1) / (4 * Q("1.415")) < Q(".016")
    assert Q(".03") * (exp_bounds(Q("3.123"))[0] - 1) / Q("3.47") > u
    assert Q(22, 7)**2 < 4 * Q("9.8") * Q(".51")**2
    assert Q(".9") + Q(".51") < Q("1.5")
    print("PASS initial disks, Cauchy tails, return bounds and high-peak constants")


def audit():
    constants()
    assert Q(3267, 117649) * (1 - Q(1, 100)) == Q(323433, 11764900) < Q(0.027499)
    assert Q(2, 3) < Q(86, 128)
    assert 512 * (Q(24, 32) + Q(7, 16) * (Q(44, 128) - Q(3, 8))) == 377
    assert 512 * (Q(27, 32) + Q(5, 512) + Q(7, 16) * (Q(58, 128) - Q(3, 8))) == Q(
        909, 2
    )
    assert panels("angular") == (7574816, 2815637)
    assert panels("divided") == (6734132, 2415354)
    src = (HERE / "zero_ridge.cpp").read_text()
    lines = record("ridge").splitlines()
    assert len(lines) == 31
    for n, (mode, mat) in enumerate([("K", zero_slope_cone.C), ("q", zero_cone.C)]):
        chunk = src.split("constexpr int C[5][5] =")[n + 1].split(";")[0]
        assert list(map(int, re.findall(r"-?\d+", chunk))) == [
            v for row in mat for v in row
        ]
        start = 1 + 15 * n
        assert lines[start] == "fixed " + mode
        leaf = 0
        totals = [0, 0, 0]
        for k, line in enumerate(lines[start + 1 : start + 15], 44):
            assert line.startswith("PASS ")
            a, b, count, split, out, ret, cone, depth = map(int, line.split()[1:])
            assert (a, b, count) == (k, k + 1, 8 * 8 * 80)
            assert count + split == out + ret + cone
            assert 0 <= depth <= 40 and min(split, out, ret, cone) >= 0
            leaf += count + split
            for i, subtotal in enumerate((out, ret, cone)):
                totals[i] += subtotal
        assert totals == [[153583, 16507, 99671], [181661, 43426, 54013]][n]
        assert leaf == [269761, 279100][n]
        print("ridge at fixed", mode, "covers all 14 panels,", leaf, "leaves")
    print("PASS both C++ matrices agree with the exact rational verifiers")


def replay(jobs):
    def py(path):
        subprocess.run([sys.executable, "-B", str(path)], cwd=ROOT, check=True)

    for file in ("zero_attachment", "zero_blocks"):
        py(ROOT / f"{file}.py")
    for name in ("radial", "band", "cone", "slope_cone"):
        py(HERE / f"zero_{name}.py")
    with TemporaryDirectory(prefix="pc3461-connect-") as d:
        for name in ("ridge", "angular", "divided"):
            exe = Path(d) / name
            flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
            subprocess.run(
                ["clang++", *flags, str(HERE / f"zero_{name}.cpp"), "-o", str(exe)],
                cwd=ROOT,
                check=True,
            )
            args = ["all"] if name == "divided" else []
            print("Running", name, flush=True)
            out = subprocess.check_output(
                [str(exe), *args, str(jobs)], cwd=ROOT, text=True
            )
            if out != record(name):
                print(out)
                raise RuntimeError(
                    f"{name} succeeded with a different subdivision. Inspect the output."
                )
            print("PASS", name, "matched recorded replay", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--records-only",
        action="store_true",
        help="check constants, coverage, counts and matrix identity without recomputing intervals",
    )
    parser.add_argument("--jobs", type=int, default=16)
    args = parser.parse_args()
    assert 1 <= args.jobs <= 32
    audit()
    if not args.records_only:
        replay(args.jobs)
