"""Replay the lower angular cover and verify its remaining boxes. See positive.md."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import gzip
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "positive_orders"))
import verify_one
import verify_negative
import verify_zero_faces

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

FLAGS = (
    "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
)
HIGH = ".015625"


def constants():
    verify_one.check_constants()
    verify_zero_faces.constants()
    verify_negative.constants()
    assert Q(float(HIGH)) == Q(1, 64)
    assert 86 * 3 >= 2 * 128
    # K=2gq(1-q)w². χ fixes K and g²p, p=(1-q)w.
    import sympy as sp

    g, q, w = sp.symbols("g q w")
    chi = (-g, -3 * q * (1 - q), (2 - 3 * q) * w)
    for expr in (2 * g * q * (1 - q) * w**2, g**2 * (1 - q) * w):
        assert sp.expand(sum(a * sp.diff(expr, t) for t, a in zip((g, q, w), chi))) == 0
    print("PASS order-two positive end and fixed-angular direction")


def compact(data, size):
    """Combine adjacent unresolved z intervals, independently of job order."""
    dz = size**3
    pieces = defaultdict(list)
    bounds = {}
    seen = 0
    for line in data.splitlines():
        label, *values = line.split()
        values = tuple(map(int, values))
        if label == "BOX":
            i, j, k, a, b = values
            pieces[i, j, a, b].append(k)
        elif label == "RIDGE":
            r, c, a, b, *rest = values
            assert (r, c, a, b) not in bounds
            bounds[r, c, a, b] = rest
        else:
            assert label == "COVER" and not seen
            result = values
            seen += 1
    assert seen == 1
    runs = []
    observed = {}
    for (i, j, a, b), zs in sorted(pieces.items()):
        cell = (i // 8, j // 8, a, b)
        zs.sort()
        orig = observed.get(cell, [1024, 0, 1024, 0, 49 * 8192, -8192, 0])
        observed[cell] = [
            min(orig[0], i),
            max(orig[1], i + size),
            min(orig[2], j),
            max(orig[3], j + size),
            min(orig[4], zs[0]),
            max(orig[5], zs[-1] + dz),
            orig[6] + len(zs),
        ]
        lo = prev = zs[0]
        for k in zs[1:]:
            assert k >= prev + dz
            if k > prev + dz:
                runs.append((i, j, a, b, lo, prev + dz))
                lo = k
            prev = k
        runs.append((i, j, a, b, lo, prev + dz))
    assert bounds == observed
    return (size, *result), runs


def read():
    panels = [
        tuple(map(int, line.split()))
        for line in (HERE / "positive_counts.txt").read_text().splitlines()
    ]
    parts = defaultdict(list)
    with gzip.open(HERE / "positive_boxes.txt.gz", "rt") as f:
        for line in f:
            p, *r = map(int, line.split())
            assert 0 <= p < len(panels)
            parts[p].append(tuple(r))
    return [(row, parts[k]) for k, row in enumerate(panels)]


def check(data):
    seen = set()
    tilts = {}
    n = leaves = tested = corners = states = unresolved = volume = depth = 0
    bysize = defaultdict(int)
    for row, runs in data:
        (
            size,
            g,
            h,
            q,
            r,
            roots,
            splits,
            initial,
            escape,
            node,
            end,
            hit,
            level,
            steps,
            gates,
            todo,
        ) = row
        assert size in (1, 2) and 0 <= g < h <= 64 and 0 <= q < r <= 86
        cells = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert seen.isdisjoint(cells)
        seen.update(cells)
        assert roots == 56 * len(cells)
        assert min(row) >= 0 and level <= 32 and gates == 0
        assert roots + splits == initial + escape + node + end + hit + todo
        dz = size**3
        total = 0
        last = None
        for i, j, a, b, z0, z1 in runs:
            cell = i // 8, j // 8
            assert cell in cells and i % size == j % size == 0
            assert abs(a) <= 128 * 2048 and abs(b) <= 128 * 2048
            assert tilts.setdefault(cell, (a, b)) == (a, b)
            assert -8192 <= z0 < z1 <= 49 * 8192 and z0 % dz == z1 % dz == 0
            if last is not None:
                assert last < (i, j, z0)
            last = i, j, z1
            total += (z1 - z0) // dz
        assert total == todo
        bysize[size] += todo
        volume += todo * size * size * dz
        n += len(runs)
        leaves += roots + splits
        tested += hit
        corners += gates
        states += steps
        unresolved += todo
        depth = max(depth, level)
    assert len(seen) == 64 * 86
    print(
        f"PASS {len(data)} panels, {len(seen)} squares, {leaves} leaves, {tested} derivatives including {corners} cone checks, {states} states, depth {depth}"
    )
    print(
        f"OPEN {unresolved} boxes in {len(tilts)} squares, {n} runs, counts by width {dict(bysize)}, volume {Q(volume,2**33)}"
    )
    return volume


def phase_records():
    rows = []
    cells = set()
    leaves = hits = steps = 0
    for line in (HERE / "positive_phase.txt").read_text().splitlines():
        label, *parts = line.split()
        assert label == "PASS"
        row = tuple(map(int, parts))
        g, h, q, r, roots, split, bound, escape, node, cap, hit, depth, work = row
        assert 32 <= g < h <= 64 and 0 <= q < r <= 12 and depth <= 43
        assert min(row) >= 0 and roots == 56 * (h - g) * (r - q)
        assert roots + split == bound + escape + node + cap + hit
        grid = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert cells.isdisjoint(grid)
        cells.update(grid)
        leaves += roots + split
        hits += hit
        steps += work
        rows.append(row)
    assert len(cells) == 32 * 12
    print(
        f"PASS phase retest, {leaves} leaves, {hits} derivative tests, {steps} states"
    )
    return rows


def replay_phase(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="pc3461-two-phase-") as folder:
        exe = Path(folder) / "phase"
        subprocess.run(
            [
                "clang++",
                *FLAGS,
                "-DPC3461_UPPER_PHASE",
                str(HERE / "upper.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )

        def run(row):
            result = subprocess.check_output(
                [str(exe), "1", *map(str, row[:4]), "0", HIGH], text=True
            )
            assert result.split() == ["PASS", *map(str, row)]

        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(run, rows))
        print("PASS replayed phase retest")


def jet_records(data):
    import upper

    upper.check_order()
    rows = [
        tuple(map(int, line.split()))
        for line in (HERE / "jets.txt").read_text().splitlines()
    ]
    slabs = []
    leaves = hits = steps = 0
    for row in rows:
        g, h, q, r, a, b, n, split, bound, escape, node, end, hit, depth, work = row
        assert (
            min(row) >= 0
            and g < h <= 64
            and q < r <= 86
            and a < b <= 192
            and depth <= 43
        )
        assert (h - g) * (r - q) * (b - a) == n
        assert n + split == bound + escape + node + end + hit
        slabs.append((g * 8, h * 8, q * 8, r * 8, a * 32768, b * 32768))
        leaves += n + split
        hits += hit
        steps += work
    # Convert each tilted run into an outer box in (1024g,1024q,2^21 w).
    D = 2**21
    large_p = small_g = 0
    for header, runs in data:
        d = header[0]
        for i, j, a, b, start, stop in runs:
            h, r = i + d, j + d
            x, y = i % 8 - 4, j % 8 - 4
            lo = start * 256 + min(a * x, a * (x + d)) + min(b * y, b * (y + d))
            hi = stop * 256 + max(a * x, a * (x + d)) + max(b * y, b * (y + d))
            assert lo > 0

            # A supplemental slab must cover the entire part that could
            # violate a strict bound, even if only at a shared face.
            def cleared(m, n):
                return m > n or any(
                    g0 <= i and h <= g1 and q0 <= j and r <= q1 and w0 <= m and n <= w1
                    for g0, g1, q0, q1, w0, w1 in slabs
                )

            # The phase retest settles this full rectangle independently.
            if i >= 256:
                assert r <= 96
                continue
            assert h <= 256
            assert cleared(lo, min(hi, max(19 * D // 32, 45 * D // 64 - i * 2048)))
            # Lower bound for p=(1-q)w using the entire run and the
            # just-certified estimate on w+g. Use 1024*D as denominator.
            wmin = max(lo, 45 * D // 64 - h * 2048)
            pnum = (1024 - r) * wmin
            # Either 12 p² > 5 or 12 q(1-q) w² > 5 g³.
            if 12 * pnum**2 > 5 * (1024 * D) ** 2:
                large_p += 1
            else:
                assert 12 * 1024 * j * (1024 - r) * wmin**2 > 5 * h**3 * D**2
                small_g += 1
            assert 25 * pnum > 6 * 1024 * D
            assert 7 * (pnum - 2 * h * (1024 - h) * (D // 1024)) > 1024 * D
            assert cleared(max(lo, 21 * D // 8 - 4 * h * 2048), hi)
            if r > 96:
                assert h <= 78 and 100 * lo > 64 * D and 100 * hi < 155 * D
                assert 2 * 7 * j * (1024 - r) * lo**2 > 1024**2 * D**2
                if r > 224:
                    assert 2 * 5 * j * (1024 - r) * lo**2 > 1024**2 * D**2
            if h > 80:
                assert r <= 96 and 2 * 9 * i * (1024 - r) * lo**2 > 1024**2 * D**2
    print(f"PASS positive-end flux bound, {large_p} runs via p and {small_g} via K")
    print(f"PASS jet bounds, {leaves} leaves, {hits} derivative tests, {steps} states")
    return rows


def replay_jets(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="pc3461-jets-") as folder:
        exe = Path(folder) / "jets"
        subprocess.run(
            ["clang++", *FLAGS, str(HERE / "jets.cpp"), "-o", str(exe)], check=True
        )
        for row in rows:
            fresh = subprocess.check_output(
                [str(exe), *map(str, row[:6]), str(min(jobs, 32))], text=True
            )
            assert tuple(map(int, fresh.split())) == row
        print("PASS replayed jet exclusions")


def replay(data, jobs):
    with tempfile.TemporaryDirectory(prefix="pc3461-two-positive-") as folder:
        exe = Path(folder) / "positive"
        subprocess.run(
            ["clang++", *FLAGS, str(HERE / "positive.cpp"), "-o", str(exe)], check=True
        )

        def run(panel):
            row, _ = panel
            size, *input_bounds = row[:5]
            raw = subprocess.check_output(
                [str(exe), "1", *map(str, input_bounds), "0", HIGH, str(size)],
                text=True,
            )
            if compact(raw, size) != panel:
                raise RuntimeError(f"Different partition or residual at {input_bounds}")

        with ThreadPoolExecutor(jobs) as pool:
            for i, _ in enumerate(pool.map(run, data), 1):
                if i % 20 == 0 or i == len(data):
                    print(f"Replayed {i}/{len(data)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only", action="store_true", help="skip adaptive integrations"
    )
    args = parser.parse_args()
    assert args.jobs > 0
    constants()
    data = read()
    check(data)
    extra = phase_records()
    rows = jet_records(data)
    if not args.records_only:
        replay_jets(rows, args.jobs)
        replay_phase(extra, args.jobs)
        replay(data, args.jobs)
