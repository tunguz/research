"""Flux-selected row zero, 45 <= j <= 61. See first43.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile

import first43_reverse
import flux
import middle
import rowtwo

if not __debug__:
    raise RuntimeError("Enable assertions.")

HERE = Path(__file__).resolve().parent
FULL = ".0009765625"
LOWER = ".00048828125"
FULL_COLUMNS = set(range(45, 49)) | set(range(58, 62))
ALL_COLUMNS = set(range(45, 62))
MODES = {"early", "rank0", "dd", "mild", "tighter", "after"}
GATE = """
        if (tracked && flips == 0 && v.lo() > 0 && c.hi() < 0 &&
            u.hi() < 0 && A.lo() > 0 && G.lo() > .8 && r.hi() < -1.77 &&
            (G*H0).hi() < 1./64)
          return NODE;
"""


TIGHT = """
        if (tracked && ((flips == 0 && v.lo() > 0) || (flips == 1 && v.hi() < 0)) && c.hi() < 0 &&
            u.hi() < 0 && A.lo() > 0 && G.lo() > .73 && r.hi() < -1.22) {
          auto [gamma, velocity, spin, second, third] = x;
          T C = plus(mul(2,gamma),-2,prod(gamma,gamma));
          C = plus(C,1,prod(spin,velocity));
          C = plus(C,1,prod(amp,second));
          T H = plus(prod(gamma,C),-1,prod(velocity,velocity));
          T R = prod(gamma,H);
          if ((G*H0).hi() < 3./128 || I(R.x,R.yr).hi() < 3./128)
            return NODE;
        }
"""


def source(mode):
    assert mode in MODES
    s = rowtwo.solver()
    marker = '#include "middle_return.hpp"'
    assert s.count(marker) == 1
    if mode != "early":
        assert s.count("n <= 3") == s.count("double h = 1. / 16384;") == 1
        s = s.replace("n <= 3", "n <= 0").replace(
            "double h = 1. / 16384;", "double h = 1. / 65536;"
        )
    gate = GATE.replace("1./64", "3./128") if mode in ("dd", "mild") else GATE
    if mode == "mild":
        gate = gate.replace(
            "G.lo() > .8 && r.hi() < -1.77", "G.lo() > .73 && r.hi() < -1.22"
        )
    if mode == "tighter":
        gate = TIGHT
    if mode == "after":
        gate = TIGHT.replace(
            "u.hi() < 0 && A.lo() > 0 && G.lo() > .73", "A.lo() > 0 && G.lo() > .73"
        )
    if mode in ("tighter", "after"):
        assert "flips == 0 && v.lo() > 0" in gate and "flips == 1 && v.hi() < 0" in gate
        assert ("u.hi() < 0" in gate) == (mode == "tighter")
    return s.replace(marker, gate + marker)


def inputs():
    assert Q(float(FULL)) == Q(1, 1024) and Q(float(LOWER)) == Q(1, 2048)
    assert Q(0.8) >= Q(4, 5) and Q(-1.77) <= Q(-177, 100)
    strips = {}
    rows = []
    for line in (HERE / "first43.txt").read_text().splitlines():
        mode, column, scale, hi, step, w, q, *data = line.split()
        assert mode in MODES
        j, m = int(column), int(scale)
        assert hi in (FULL, LOWER)
        assert 45 <= j <= 61 and m in (1, 2, 4, 8, 16)
        assert 0 < Q(float(step)) <= Q(0.315)
        assert 0 < Q(float(w)) <= 8192 and 0 < Q(float(q)) <= 8
        assert 2 * Q(128, 256 * m) == Q(1, m) <= 1
        a, b, c, d, roots, splits, bound, escape, node, cap, hit, depth, states = map(
            int, data
        )
        assert min(map(int, data)) >= 0
        assert (a, b) == (0, m) and j * m <= c < d <= (j + 1) * m
        assert (
            roots == 56 * m * (d - c)
            and bound + escape + node + cap + hit == roots + splits
        )
        assert depth <= 55 and states <= 200 * (roots + 2 * splits)
        assert max(256 * m, 49 * 64) * 2**depth < 2**53
        strips.setdefault((j, hi), []).append((Q(c, m), Q(d, m)))
        rows.append((states, mode, m, hi, step, w, q, data))
    assert set(strips) == {
        (j, FULL if j in FULL_COLUMNS else LOWER) for j in ALL_COLUMNS
    }
    for (j, hi), panels in strips.items():
        edge = Q(j)
        for a, b in sorted(panels):
            assert edge == a < b
            edge = b
        assert edge == j + 1
    return rows


def reverse(jobs):
    first43_reverse.check(bool(jobs))
    subprocess.run([sys.executable, "-B", "zerovalley.py"], cwd=HERE, check=True)


def records(full=False):
    rows = inputs()
    if full:
        return {(0, int(d[2]) // m) for _, _, m, hi, *_, d in rows if hi == FULL}
    squares = {(0, int(d[2]) // m) for _, _, m, *_, d in rows}
    leaves = sum(int(d[4]) + int(d[5]) for *_, d in rows)
    hits = sum(int(d[-3]) for *_, d in rows)
    states = sum(r[0] for r in rows)
    depth = max(int(d[-2]) for *_, d in rows)
    assert (len(rows), leaves, hits, states, depth) == (
        75,
        8213866,
        755153,
        966272545,
        31,
    )
    print(
        f"PASS first43, {len(squares)} squares, {len(rows)} panels, {leaves} leaves, {hits} strict tests, {states} states, depth {depth}",
        flush=True,
    )
    return squares


def replay(jobs):
    reverse(jobs)
    rows = inputs()
    with tempfile.TemporaryDirectory(prefix="first43-") as tmp:
        for mode in {row[1] for row in rows}:
            subprocess.run(
                [
                    "clang++",
                    *middle.FLAGS,
                    *flux.FLAGS["edge"],
                    "-x",
                    "c++",
                    "-",
                    "-o",
                    Path(tmp) / mode,
                ],
                input=source(mode),
                text=True,
                cwd=HERE,
                check=True,
            )

        def run(row):
            _, mode, m, hi, step, w, q, d = row
            cmd = [Path(tmp) / mode, "1", *d[:4], "0", hi, step, w, q, str(128 * m)]
            got = subprocess.check_output(cmd, text=True)
            assert got.split() == ["PASS", *d], (cmd, got)

        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(run, sorted(rows, reverse=True)))
        print(f"PASS first43 replay, {len(rows)} panels")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument("--jobs", type=int, choices=range(1, 33), metavar="N")
    args = p.parse_args()
    flux.constants()
    for name in ("outer", "sides", "strip"):
        flux.records(name)
    records()
    if args.jobs:
        replay(args.jobs)
    else:
        reverse(None)
