"""Verify the two remaining positive order-one sections. See sections.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import inf, nextafter
from pathlib import Path
import subprocess
import tempfile

import limit_cone
import next_verify
import positive_end
import verify_zero_faces

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def constants():
    next_verify.constants()
    verify_zero_faces.constants()  # degree 22, including the scale variation
    positive_end.identities()
    positive_end.constants()
    limit_cone.verify("extended")

    # Strict comparisons with rounded decimal literals imply rational bounds.
    for x in (".65", ".85", ".17", ".14", "2.35", "2.4", "2.83"):
        assert Q(nextafter(float(x), -inf)) < Q(x) < Q(nextafter(float(x), inf))
    assert Q(1, 1024) == Q(float(next_verify.HIGH))
    assert 8 * Q(1, 1024) == Q(1, 128)
    # Tilt displacements in the two grids. Left cover checked by verify_one.
    assert 2 * 128 * Q(1, 256) <= 1
    assert (5 + 25) * Q(1, 2048) < 1
    cuts = [-1] + [Q(j, 32) for j in range(129)] + [16, 49]
    assert len(cuts) == 132 and cuts[-3] == 4
    assert all(x < y for x, y in zip(cuts, cuts[1:]))
    assert 11 + 41 <= 52 and 6 + 41 <= 52
    # Check the actual mesh endpoints in the less obvious wide bins.
    assert (10 - 6, 10 + 6) == (4, 16)
    assert (Q("32.5") - Q("16.5"), Q("32.5") + Q("16.5")) == (16, 49)
    print("PASS strict thresholds, both tilted grids and angular overlap")


def records(reverse):
    panel = "right" if reverse else "left"
    path = HERE / f"sections_{panel}.txt"
    expected = (
        {(i, j) for i in range(32) for j in range(8)}
        if reverse
        else {(0, j) for j in range(44, 58)}
    )
    seen, rows = set(), []
    leaves = caps = cuts = states = depth = 0
    for line in path.read_text().splitlines():
        label, *nums = line.split()
        assert label == "PASS"
        (
            g,
            h,
            q,
            r,
            roots,
            splits,
            bounds,
            esc,
            nodal,
            end,
            hits,
            level,
            steps,
            gates,
        ) = map(int, nums)
        assert 0 <= g < h <= 128 and 0 <= q < r <= 128
        cells = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert cells <= expected and seen.isdisjoint(cells)
        seen.update(cells)
        assert roots == len(cells) * (131 if reverse else 56)
        assert min(splits, bounds, esc, nodal, end, hits, level, steps, gates) >= 0
        assert 0 <= gates <= hits and level <= 41
        assert roots + splits == bounds + esc + nodal + end + hits
        leaves += roots + splits
        caps += hits - gates
        cuts += gates
        states += steps
        depth = max(depth, level)
        rows.append(([*nums[:4], str(int(reverse))], line))
    assert seen == expected and cuts > 0
    print(
        f"PASS {panel}, {len(seen)} squares, {leaves} leaves, {caps} direct "
        f"tangents, {cuts} cuts, {states} states, maximum depth {depth}",
        flush=True,
    )
    return rows


def check_join():
    """Check both covers against the actual cuts used by the preliminary sweeps."""
    entire = {(i, j) for i in range(64) for j in range(86)}
    site = {}
    leaves = direct = cuts = states = 0
    for name, reverse in (("flux", False), ("node", True)):
        early, late = set(), set()
        for (a, b, c, d), line, _ in next_verify.records(name):
            early.update(
                (i, j) for i in range(int(a), int(b)) for j in range(int(c), int(d))
            )
            values = list(map(int, line.split()[1:]))
            leaves += values[4] + values[5]
            direct += values[10]
            states += values[12]
        side = "right" if reverse else "left"
        for line in (HERE / f"sections_{side}.txt").read_text().splitlines():
            a, b, c, d, roots, splits, _, _, _, _, hits, _, work, gates = map(
                int, line.split()[1:]
            )
            late.update((i, j) for i in range(a, b) for j in range(c, d))
            leaves += roots + splits
            direct += hits - gates
            cuts += gates
            states += work
        factor = 8 if reverse else 1
        assert late == {
            (factor * i + x, factor * j + y)
            for i, j in entire - early
            for x in range(factor)
            for y in range(factor)
        }
        site[name] = (min(q for _, q in late), 1 + max(q for _, q in late))
    # Check disjointness even of the closed q intervals in the two meshes.
    assert Q(site["node"][1], 1024) < Q(site["flux"][0], 128)
    print(
        f"PASS both orientation covers, {leaves} leaves, {direct} direct "
        f"derivatives, {cuts} cuts, {states} states",
        flush=True,
    )


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="order-one-cuts-") as tmp:
        exe = Path(tmp) / "sections"
        flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
        subprocess.run(
            ["clang++", *flags, str(HERE / "sections.cpp"), "-o", str(exe)], check=True
        )

        # Split large rows into their independent (g,q) squares so that
        # a broad panel cannot occupy a single worker for the whole run.
        def shot(args):
            out = subprocess.check_output([str(exe), "1", *map(str, args)], text=True)
            label, *nums = out.strip().split()
            assert label == "PASS"
            vals = list(map(int, nums))
            assert vals[:4] == list(args[:4]) and len(vals) == 14
            return vals[4:]

        with ThreadPoolExecutor(jobs) as pool:
            batches = []
            for args, ref in sorted(rows, key=lambda row: -int(row[1].split()[-2])):
                g, h, q, r, rev = map(int, args)
                tasks = [
                    pool.submit(shot, (i, i + 1, j, j + 1, rev))
                    for i in range(g, h)
                    for j in range(q, r)
                ]
                batches.append((args, ref, tasks))
            for args, ref, tasks in batches:
                totals = [
                    max(col) if i == 7 else sum(col)
                    for i, col in enumerate(zip(*(f.result() for f in tasks)))
                ]
                if totals != list(map(int, ref.split()[5:])):
                    raise RuntimeError(
                        f"Unexpected subdivision for {args}\n{totals}\n{ref}"
                    )
                print(ref, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only", action="store_true", help="skip all adaptive integrations"
    )
    parser.add_argument("--panel", choices=("left", "right", "both"), default="both")
    args = parser.parse_args()
    assert args.jobs > 0
    constants()
    rows = []
    if args.panel != "left":
        rows.extend(records(True))
    if args.panel != "right":
        rows.extend(records(False))
    if args.panel == "both":
        check_join()
    if not args.records_only:
        replay(rows, args.jobs)


if __name__ == "__main__":
    main()
