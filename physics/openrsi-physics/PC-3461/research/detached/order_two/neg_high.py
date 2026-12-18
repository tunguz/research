"""Close the 48 large-q squares in the order-two negative-end flux sweep."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
import subprocess
import tempfile

import sympy as sp

import axis

HERE = Path(__file__).resolve().parent
UPPER = ".00390625"

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def squares():
    return {(i, j) for i in range(3) for j in range(112, 128)}


def check_energy():
    """An optional exclusion at a point where the warp is increasing."""
    r, a, z, G = sp.symbols("r a z G")
    C = 6 * G - 4
    energy = r * (a + z) - a**2 + a * z - z**2 - C
    assert sp.expand(energy.subs(z, 0) - (r * a - a**2 - C)) == 0
    assert sp.expand(energy.subs(z, r) - (2 * r * a - a**2 - C)) == 0
    peak = r**2 / 4 + 3 * r * a / 2 - 3 * a**2 / 4 - C
    assert sp.expand(peak - energy - (z - (r + a) / 2) ** 2) == 0


def records(energy=False):
    """Check the direct records and their exact placement in the earlier holes."""
    assert Fraction(float(UPPER)) == Fraction(1, 256)
    assert Fraction(0.34) < Fraction(".42")
    assert 3 * 16 < 128  # g centres in this sweep are all below 1/16.
    gaps = {
        (i, j) for g, h, q, r in axis.RESIDUAL for i in range(g, h) for j in range(q, r)
    }
    assert squares() == {(i, j) for i, j in gaps if j >= 112}
    seen = set()
    rows = []
    leaves = hits = states = depth = 0
    filename = "neg_high_energy.txt" if energy else "neg_high.txt"
    for line in (HERE / filename).read_text().splitlines():
        label, *parts = line.split()
        assert label == "PASS"
        g, h, q, r, roots, splits, bound, escape, node, end, hit, level, steps = map(
            int, parts
        )
        assert (g, q) in squares() and (g, q) not in seen
        assert h == g + 1 and r == q + 1 and roots == 56
        assert min(splits, bound, escape, node, end, hit, level, steps) >= 0
        assert level <= 43 and bound + escape + node + end + hit == roots + splits
        seen.add((g, q))
        leaves += roots + splits
        hits += hit
        states += steps
        depth = max(depth, level)
        rows.append((steps, parts[:4], line))
    if energy:
        check_energy()
        assert seen == {(i, 127) for i in range(3)}
    else:
        assert seen == squares() and len(seen) == 48
    print(
        f"PASS {len(seen)} negative-end high-q squares, {leaves} leaves, "
        f"{hits} direct derivatives, {states} states, maximum depth {depth}",
        flush=True,
    )
    return rows


def replay(rows, jobs, energy=False):
    with tempfile.TemporaryDirectory(prefix="pc3461-two-neg-high-") as folder:
        exe = Path(folder) / "direct"
        flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
        source = HERE / "axis.cpp"
        if energy:
            generated = source.read_text()
            anchor = "        I H0 = "
            assert generated.count(anchor) == 1
            source = Path(folder) / "energy.cpp"
            source.write_text(
                generated.replace(anchor, '#include "neg_high.hpp"\n' + anchor)
            )
        subprocess.run(
            ["clang++", *flags, "-I", str(HERE), str(source), "-o", str(exe)],
            check=True,
        )

        def run(row):
            _, bounds, expected = row
            fresh = subprocess.check_output(
                [str(exe), "1", *bounds, "0", UPPER], text=True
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
    parser.add_argument(
        "--energy",
        action="store_true",
        help="recheck the final three squares with the energy exclusion",
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 16
    axis.constants()
    rows = records(args.energy)
    if not args.records_only:
        replay(rows, args.jobs, args.energy)


if __name__ == "__main__":
    main()
