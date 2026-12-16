"""The two-sign cover oriented at the middle zero. See middle.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "order_two"))
import continuation
import upper

if not __debug__:
    raise RuntimeError("Enable assertions.")

FLAGS = (
    "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
)
MODES = {
    "middle": [],
    "arc": ["-DPC3461_THREE_CURVATURE"],
    "wing": ["-DPC3461_THREE_CURVATURE", "-DPC3461_MIDDLE_POSITIVE"],
}
BANDS = {
    "octave": (".0078125", ".015625"),
    "lower": (".015625", ".0234375"),
    "sixth": (".0234375", ".02734375"),
    "middle": (".02734375", ".03125"),
    "wing": (".03125", ".0390625"),
}


# The 24 original pilot records are included in the full band exactly once.
def endpoints(band):
    return BANDS["octave" if band == "pilot" else band]


def constants():
    upper.check_constants()
    upper.check_cone()
    continuation.check_estimates()
    # Three interior zeros, eight successive quadrants.
    assert [
        ("-" if ((j + 1) // 2) % 2 else "+") + ("-" if (j // 2) % 2 else "+")
        for j in range(8)
    ] == ["++", "-+", "--", "+-", "++", "-+", "--", "+-"]
    assert Q(0.333) < Q(1, 3) < Q(0.334)
    assert Q(".421") / Q(".839") < Q(0.51)
    # 2 sin(t) <= (9/4)t cos(t) on [0,.51] by alternating Taylor bounds.
    # After division by t, the upper bound on the difference increases in t.
    t = Q(0.51)
    assert 2 * (1 - t * t / 6 + t**4 / 120) < Q(9, 4) * (1 - t * t / 2)
    assert Q(9, 8) - Q(1, 3) > 0
    # Sturm potential for Y = Q^(1/4) v.
    G, r, u, v = sp.symbols("G r u v")
    rs = 6 * G - 2 - r**2 / 2
    us = r * u - G * v
    vs = 10 * u - 3 * r * v / 2
    vss = 10 * us - 3 * (rs * v + r * vs) / 2
    potential = 35 * G / 2 - Q(5, 2) - 35 * r**2 / 16
    assert sp.expand(vss + r * vs / 2 + (rs / 4 + r * r / 16 + potential) * v) == 0
    assert potential.subs({G: 1, r: 0}) == 15
    assert 15 * Q(0.81) ** 2 < Q("3.14") ** 2
    # The angular differential and both partials on a tilted box.
    g, q, w, a, b, c, d = sp.symbols("g q w a b c d")
    K = 2 * g * q * (1 - q) * w**2
    kg, kq, kw = [K.diff(z) for z in (g, q, w)]
    assert (
        sp.expand(
            kg * g * (1 - g) * a
            + kq * q * (1 - q) * b
            - kw * w * ((1 - g) * a + (1 - 2 * q) * b) / 2
        )
        == 0
    )
    assert sp.expand(kg + c * kw - 2 * q * (1 - q) * w * (w + 2 * c * g)) == 0
    assert (
        sp.expand(kq + d * kw - 2 * g * w * ((1 - 2 * q) * w + 2 * d * q * (1 - q)))
        == 0
    )
    assert Q(128, 256) * 2 == 1 and 46 + 6 <= 52
    assert Q(0.37) < Q(0.42) < Q(".421")
    assert Q(85, 128) < Q(2, 3) < Q(86, 128)
    assert Q(float(BANDS["middle"][1])) == Q(float(BANDS["wing"][0])) == Q(1, 32)
    # The generalized comparison y=-Bt/(1-Bt²/4) is a subsolution.
    B, t = sp.symbols("B t")
    D = 1 - B * t * t / 4
    y = -B * t / D
    assert (
        sp.cancel(
            (y.diff(t) + B + y * y / 2) * D**2 + B**2 * t**2 / 4 - B**3 * t**4 / 16
        )
        == 0
    )
    print("PASS middle zero, step comparison, Sturm spacing and tilted angular tests")


def records(band):
    seen, rows = set(), []
    nx, ny = (64, 86) if band == "wing" else (128, 128)
    leaves = hits = states = depth = 0
    lines = (HERE / f"{band}.txt").read_text().splitlines()
    if band == "octave":
        corner = (HERE / "corner.txt").read_text().splitlines()
        assert len(lines) == 5476 and len(corner) == 1024
        assert all(int(z.split()[2]) <= 32 and int(z.split()[4]) <= 32 for z in corner)
        lines.extend(corner)
        assert all(z.split()[0] == "arc" for z in lines)
        pilot = (HERE / "pilot.txt").read_text().splitlines()
        assert len(set(pilot)) == 24 and set(pilot) <= set(lines)
    for line in lines:
        mode, *data = line.split()
        assert mode in MODES and (mode == "wing") == (band == "wing")
        i, h, j, r, roots, splits, bound, escape, node, cap, hit, level, work = map(
            int, data
        )
        assert 0 <= i < h <= nx and 0 <= j < r <= ny
        cells = {(a, b) for a in range(i, h) for b in range(j, r)}
        assert not cells.intersection(seen)
        seen.update(cells)
        assert roots == 56 * len(cells)
        assert min(splits, bound, escape, node, cap, hit, level, work) >= 0
        assert level <= 48 and roots + splits == bound + escape + node + cap + hit
        assert work <= 200 * (roots + 2 * splits)
        leaves += roots + splits
        hits += hit
        states += work
        depth = max(depth, level)
        rows.append((work, mode, data))
    if band == "pilot":
        assert len(rows) == len(seen) == 24
        assert all(mode == "arc" for _, mode, _ in rows)
        print("Checking just the 24 pilot rows of the full band.")
    else:
        assert len(seen) == nx * ny
    low, high = (Q(float(z)) for z in endpoints(band))
    print(
        f"PASS {band}, [{low},{high}], {len(seen)} squares, {leaves} leaves, "
        f"{hits} strict tests, {states} states, depth {depth}",
        flush=True,
    )
    return rows


def replay(band, rows, jobs, *, modes=MODES, interval=None):
    interval = endpoints(band) if interval is None else interval
    with tempfile.TemporaryDirectory(prefix="three-middle-") as t:
        bins = {}
        if band == "wing":
            # These are exactly the nine additional sections checked in positive.py.
            code = (HERE / "positive.cpp").read_text()
            start = code.index(
                "// Additional sufficient bounds on the last sign sector."
            )
            block = code[start:].split("#endif")[0].strip()
            assert "double bounds[][11]" in block and "#" not in block
            (Path(t) / "positive_return.hpp").write_text(block + "\n")
        for mode in sorted(set(m for _, m, _ in rows)):
            exe = Path(t) / mode
            subprocess.run(
                [
                    "clang++",
                    *FLAGS,
                    *modes[mode],
                    "-I",
                    t,
                    str(HERE / "middle.cpp"),
                    "-o",
                    str(exe),
                ],
                check=True,
            )
            bins[mode] = str(exe)

        def run(row):
            _, mode, data = row
            fresh = subprocess.check_output(
                [bins[mode], "1", *data[:4], *interval], text=True
            )
            if fresh.split() != ["PASS", *data]:
                raise RuntimeError(f"Inspect {band} {mode} {data[:4]}, got {fresh}")

        with ThreadPoolExecutor(jobs) as pool:
            work = [pool.submit(run, row) for row in sorted(rows, reverse=True)]
            for i, f in enumerate(as_completed(work), 1):
                f.result()
                if i % 100 == 0 or i == len(work):
                    print(f"Replayed {band} {i}/{len(work)}", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--records-only", action="store_true")
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument(
        "--pilot", action="store_true", help="only check 24 trial squares below 1/64"
    )
    args = p.parse_args()
    assert 1 <= args.jobs <= 32
    constants()
    for band in ("pilot",) if args.pilot else BANDS:
        rows = records(band)
        if not args.records_only:
            replay(band, rows, args.jobs)
