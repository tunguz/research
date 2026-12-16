"""Order two from the negative end, without a central-flux assumption."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
import subprocess
import tempfile

import axis

HERE = Path(__file__).resolve().parent
LOW = ".00390625"
HIGH = ".0078125"

if not __debug__:
    raise RuntimeError("Enable assertions")


def solver_source():
    """Drop precisely the two blocks of central-flux exclusions in axis.cpp."""
    source = (HERE / "axis.cpp").read_text()
    first = """      if ((q - (1 - q) * g * g * g).hi() <= 0)
        return BOUND;"""
    second = """        if (G.lo() >= .7421875 && r.lo() > 0 &&
            (12 * G - 4 - sq(r)).lo() >= 0 && A.lo() >= 0)
          return ESCAPE;
        if (G.lo() >= .875 && r.lo() > 0 && r.hi() <= 3 && A.lo() >= 0)
          return ESCAPE;
        if ((2 * sq(G * H0) - ang).lo() > 0) {
          I U = c * u, V = -c * v, S = 2 * G * (A + r * U) + G * G * V - A * U;
          if ((r * H0 - S).lo() > 0 && (G * S + A * H0).lo() > 0)
            return NODE;
        }
"""
    for block in (first, second):
        assert source.count(block) == 1
        source = source.replace(block, "")
    return source


def compile_solver(folder):
    """Build only the direct mode, which does not use the two-end alternative."""
    cpp = Path(folder) / "free.cpp"
    exe = Path(folder) / "free"
    cpp.write_text(solver_source())
    flags = "-std=c++20 -O3 -ffp-contract=off -frounding-math -fno-fast-math -pthread".split()
    subprocess.run(
        ["clang++", *flags, "-I", str(HERE), str(cpp), "-o", str(exe)], check=True
    )
    return exe


def constants():
    assert Fraction(float(LOW)) == Fraction(1, 256)
    assert Fraction(float(HIGH)) == Fraction(1, 128)
    solver_source()
    axis.constants()


def records():
    seen = set()
    rows = []
    leaves = hits = states = depth = 0
    for line in (HERE / "neg_high_free.txt").read_text().splitlines():
        label, *parts = line.split()
        assert label == "PASS"
        g, h, q, r, roots, splits, bound, escape, node, end, hit, level, steps = map(
            int, parts
        )
        assert 80 <= g < h <= 128 and 0 <= q < r <= 128
        cells = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert seen.isdisjoint(cells)
        seen.update(cells)
        assert roots == 56 * len(cells)
        assert min(splits, bound, escape, node, end, hit, level, steps) >= 0
        assert level <= 43 and bound + escape + node + end + hit == roots + splits
        leaves += roots + splits
        hits += hit
        states += steps
        depth = max(depth, level)
        rows.append((steps, parts[:4], line))
    assert len(seen) == 48 * 128
    print(
        f"PASS {len(seen)} unrestricted negative-end squares, {leaves} leaves, "
        f"{hits} direct derivatives, {states} states, maximum depth {depth}",
        flush=True,
    )
    return rows


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="pc3461-two-high-free-") as folder:
        exe = compile_solver(folder)

        def run(row):
            _, bounds, expected = row
            fresh = subprocess.check_output(
                [str(exe), "1", *bounds, LOW, HIGH], text=True
            ).strip()
            if fresh != expected:
                raise RuntimeError(f"Inspect {bounds}, different partition {fresh}")
            print(fresh, flush=True)

        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(run, sorted(rows, reverse=True)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only", action="store_true", help="skip the integrations"
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 16
    constants()
    rows = records()
    if not args.records_only:
        replay(rows, args.jobs)


if __name__ == "__main__":
    main()
