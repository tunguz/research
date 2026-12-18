"""Replay the order-zero prescribed-slope strip. See zero_strip.md."""

import argparse
from math import nextafter
from fractions import Fraction as Q
from pathlib import Path
import re
import subprocess
import tempfile

import sympy as sp

import verify_zero_faces

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def constants():
    verify_zero_faces.constants()
    # Check the actual binary64 cutoffs and rational squared ratios.
    code = (HERE / "zero_strip.cpp").read_text()
    table = code.split("Bounds panels[] = {")[1].split("};")[0]
    boxes = re.findall(r"\{(.*?)\}", table)
    assert len(boxes) == 3
    K0 = Q(3267, 117649)
    for row, (K, low, high) in zip(
        boxes,
        [
            (K0 / 2, Q(2, 5), Q(5, 3)),
            (K0 / 4, Q(7, 25), Q(2, 5)),
            (3 * K0 / 4, Q(4, 5), Q(5, 4)),
        ],
    ):
        cap, a, b, c, d = row.split(",")
        assert Q(float(cap)) > K
        assert Q(int(a), int(b)) == low**2
        assert Q(int(c), int(d)) == high**2
    assert Q(nextafter(0.04, 0.0)) < Q(1, 25) and Q(0.3334) > Q(1, 3)
    # Terminal time is bounded using B.lo() >= 5 as well as T.hi() < .04.
    T = Q(1, 25)
    H = 1 - 8 * T
    assert Q(5, 2) - 43 * T / (3 * H**2) > 30 * T
    # The Z rows follow the factor-12 proof, using |delta h| <= 3Z here.
    rows = (
        8 / H + 54 * T / H**2,
        ((27 + 32 + 20) / H + 12 * T * (18 + 6) / H**2) / 8,
        ((16 * 6 + 5 * 20 + 3 * 6) / H + 12 * T * 5 * 6 / H**2) / 20,
    )
    assert max(rows) < 30
    # Averages of H^-2 with C between -2 and 4 and the integrated remainder.
    t, L, c = sp.symbols("t L c")
    assert sp.simplify(sp.diff(t / (1 - 2 * c * t), t) - (1 - 2 * c * t) ** -2) == 0
    integral = sp.integrate((sp.exp(30 * (L - t)) - 1) / 30, (t, 0, L))
    assert sp.simplify(integral - (sp.exp(30 * L) - 1 - 30 * L) / 900) == 0
    # Tilt box and source vectors.
    assert 128 * 2 * Q(1, 256) == 1
    grid = [-1, *[Q(i, 32) for i in range(49)], *[Q(i, 2) for i in range(4, 9)], 16, 17]
    assert len(grid) == 57 and all(a < b for a, b in zip(grid, grid[1:]))
    g, q, w = sp.symbols("g q w")
    angular = 2 * g * q * (1 - q) * w**2
    for u in [(g, 0, -w / 2), (0, q * (1 - q), -w * (1 - 2 * q) / 2)]:
        assert (
            sp.expand(sum(sp.diff(angular, x) * v for x, v in zip((g, q, w), u))) == 0
        )
    # On the limiting A face the lowest eigenvalue is already negative
    # for m=9/43. This puts every affine ratio inside the verified interval.
    x = sp.Symbol("x")
    m = sp.Rational(9, 43)
    assert (1 - 2 * m) / (1 - 4 * m) == sp.Rational(25, 7)
    f = (1 - x * x) * (1 - 3 * m + m * x)
    w = 1 - 2 * x + 3 * x**2 - 2 * x**3
    val = sp.integrate(
        f**4 * sp.diff(w, x) ** 2 + (6 - 28 * m * (1 - x)) * f**3 * w**2, (x, -1, 1)
    )
    assert val == -sp.Rational(2926287872, 2617998147765)
    print("PASS limiting affine ratio strictly below 25/7 by cubic trial")
    print("PASS slope windows, cap cone, log variation, tilted boxes and directions")


def records():
    expected = {(i, j) for i in range(64) for j in range(86)}
    inputs = []
    for panel in (2, 0, 1):
        seen = set()
        leaves = hits = steps = depth = 0
        for line in (HERE / "zero_strip_replay.txt").read_text().splitlines():
            index, info = line.split(" ", 1)
            assert int(index) in (0, 1, 2)
            if int(index) != panel:
                continue
            status, *values = info.split()
            assert status == "PASS"
            a, b, c, d, n, s, r, h, v, e, z, l, k = map(int, values)
            assert 0 <= a < b <= 64 and 0 <= c < d <= 86
            region = {(i, j) for i in range(a, b) for j in range(c, d)}
            assert seen.isdisjoint(region)
            seen.update(region)
            assert n == len(region) * 56
            assert min(s, r, h, v, e, z, l, k) >= 0 and n + s == r + h + v + e + z
            assert l <= 43
            leaves += n + s
            hits += z
            steps += k
            depth = max(depth, l)
            inputs.append((panel, values[:4], info))
        assert seen == expected
        print(
            f"PASS panel {panel}, {len(seen)} squares, {leaves} leaves, "
            f"{hits} derivative tests, {steps} states, depth {depth}",
            flush=True,
        )
    return inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", default=8, type=int)
    parser.add_argument(
        "--records-only",
        action="store_true",
        help="check bounds and tiling, skip interval propagation",
    )
    parser.add_argument(
        "--panel",
        type=int,
        choices=(0, 1, 2),
        help="recompute interval propagation only on this panel",
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 16
    constants()
    inputs = records()
    if args.records_only:
        return
    with tempfile.TemporaryDirectory(prefix="pc3461-strip-") as tmp:
        exe = Path(tmp) / "strip"
        flags = "-O3 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -pthread".split()
        subprocess.run(
            ["clang++", *flags, str(HERE / "zero_strip.cpp"), "-o", str(exe)],
            check=True,
        )
        for panel, coords, expected in inputs:
            if args.panel is not None and panel != args.panel:
                continue
            actual = subprocess.check_output(
                [str(exe), str(args.jobs), *coords, str(panel)], text=True
            ).strip()
            print(panel, actual, flush=True)
            if actual != expected:
                raise RuntimeError(
                    "Subdivision differs from record. Inspect this panel."
                )


if __name__ == "__main__":
    main()
