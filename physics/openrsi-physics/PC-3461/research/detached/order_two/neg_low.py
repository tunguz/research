"""Replay the low-q supplement to the negative inward order-two argument."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import sympy as sp
import axis

HERE = Path(__file__).resolve().parent
FLAGS = (
    "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
)
if not __debug__:
    raise RuntimeError("Enable assertions")


def constants():
    # The old right alternative and the opposite-end derivative theorem.
    axis.constants()
    axis.bridge.records()
    axis.records()
    subprocess.run(
        [sys.executable, "-B", str(HERE / "positive.py"), "--records-only"], check=True
    )
    assert Q(1, 256) <= Q(1, 64)
    # Late section. Both decay rates are positive for b >= 3.
    b, g, u, v, h = sp.symbols("b G U V h")
    rate = b - 6 / b
    assert rate.subs(b, 3) > 0 and sp.cancel((2 / b) / rate - 2 / (b * b - 6)) == 0
    # Earlier section. Derivative of h=bV/U, divided by b.
    bd = b**2 / 2 + 2 - 6 * g
    ud = g * v - b * u
    vd = Q(3, 2) * b * v - 10 * u
    f = ((bd * v / u + b * vd / u - b * v * ud / u**2) / b).subs(v, h * u / b)
    assert sp.cancel(f + 10 - 3 * h - (2 - 6 * g - g * h) * h / b**2) == 0
    assert bd.subs({b: 2, g: Q(1, 2)}) > 0
    assert f.subs({b: 2, g: 0, h: Q(14, 5)}) < 0
    assert f.subs({b: 2, g: Q(1, 2), h: 5}) > 0
    assert Q(1, 2) * 5 < 2**2
    # Lower comparison parabola for Q in units of the sample value.
    C, L, y = sp.symbols("C L y")
    lower = (1 - y / L) * (1 - C * L * y / 2)
    assert lower.subs(y, 0) == 1 and lower.subs(y, L) == 0
    assert sp.diff(lower, y, 2) == C
    print("PASS comparison at b >= 3, final-lobe barriers and cap parabola")


def records():
    remaining = {
        (i, j) for g, h, q, r in axis.RESIDUAL for i in range(g, h) for j in range(q, r)
    }
    target = {(i, j) for i, j in remaining if j < 112}
    assert len(target) == 18
    seen = set()
    rows = []
    leaves = states = conditional = hits = depth = 0
    it = iter((HERE / "neg_low.txt").read_text().splitlines())
    for line in it:
        mode, *header = line.split()
        assert mode in ("BASE", "LATE", "EARLY") and header[0] == "BRIDGE"
        extra, gates = map(int, header[1:])
        label, *numbers = next(it).split()
        assert label == "PASS"
        i, h, j, r, roots, split, bound, escape, bad, end, hit, n, steps = map(
            int, numbers
        )
        assert (i, j) in target and (i, j) not in seen
        seen.add((i, j))
        assert h == i + 1 and r == j + 1 and roots == 56
        assert min(split, bound, escape, bad, end, hit, n, steps, extra, gates) >= 0
        assert roots + split == bound + escape + bad + end + hit
        assert n <= 43 and extra <= bad and gates <= hit
        conditional += extra
        hits += hit
        depth = max(depth, n)
        leaves += roots + split
        states += steps
        rows.append((mode, numbers[:4], header + [label] + numbers))
    assert seen == target
    assert remaining - seen == {(i, j) for i in range(3) for j in range(112, 128)}
    print(
        f"PASS low-q supplement, {len(seen)} squares, {leaves} leaves, {conditional} conditional exclusions, {hits} derivative tests, {states} sampled states, depth {depth}"
    )
    return rows


def build(directory, mode):
    # Keep the exact old arithmetic and split tree. The early section uses
    # a finer w weight. This changes the split order, never the domain.
    source = (HERE / "axis.cpp").read_text()
    anchor = "        if (r.hi() <= -3) {"
    flags = FLAGS + ["-DPC3461_TWO_BRIDGE", "-I", str(HERE)]
    if mode != "BASE":
        assert source.count(anchor) == 1
        source = source.replace(anchor, '#include "neg_low.hpp"\n' + anchor)
    if mode == "EARLY":
        weight = "(fine() ? 92 : 32)"
        assert source.count(weight) == 1
        source = source.replace(weight, "256")
        flags.append("-DPC3461_NEG_LOW_EARLY")
    exe = directory / mode
    input_file = exe.with_suffix(".cpp")
    input_file.write_text(source)
    subprocess.run(["clang++", *flags, str(input_file), "-o", str(exe)], check=True)
    return exe


def replay(rows, jobs):
    with TemporaryDirectory(prefix="two-low-") as work:
        bins = {mode: build(Path(work), mode) for mode in sorted({r[0] for r in rows})}

        def run(row):
            mode, indices, expected = row
            result = subprocess.check_output(
                [str(bins[mode]), "1", *indices, "0", ".00390625"], text=True
            )
            if result.split() != expected:
                raise RuntimeError(f"Different subdivision for {mode} {indices}")
            print("PASS", mode, *indices, flush=True)

        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(run, rows))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument(
        "--records-only", action="store_true", help="skip adaptive integrations"
    )
    args = p.parse_args()
    assert 1 <= args.jobs <= 18
    constants()
    rows = records()
    if not args.records_only:
        replay(rows, args.jobs)
