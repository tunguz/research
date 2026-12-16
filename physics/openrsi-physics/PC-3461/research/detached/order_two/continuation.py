"""Order-two angular transport, from 1/256 through 1/64. See continuation.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

import neg_high_free
import positive
import upper

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions.")

RANGES = {
    "ascending": (".0078125", ".015625"),
    "descending": (".00390625", ".0078125"),
}
# The integration numerator and the weight of the third coordinate.
MODES = {
    "reg": (".42", 12),
    "31032": (".31", 32),
    "34003": (".34", 3),
    "34012": (".34", 12),
    "fall": (".375", 4),
    "tiny": (".29", 96),
}


def check_estimates():
    assert tuple(map(lambda x: Q(float(x)), RANGES["ascending"])) == (
        Q(1, 128),
        Q(1, 64),
    )
    assert RANGES["descending"] == (neg_high_free.LOW, neg_high_free.HIGH)
    assert Q(float(neg_high_free.LOW)) == Q(1, 256)
    assert neg_high_free.HIGH == RANGES["ascending"][0]
    assert RANGES["ascending"][1] == upper.BANDS["middle"][0] == positive.HIGH
    assert all(0 < float(h) <= 0.42 and 0 < z for h, z in MODES.values())
    # Strict slack for all decimal guards.
    for guard, bound in (
        (0.159, ".16"),
        (0.119, ".12"),
        (0.089, ".09"),
        (0.239, ".24"),
        (0.364, ".365"),
        (0.609, ".61"),
        (0.179, ".18"),
        (0.199, ".2"),
        (0.149, ".15"),
        (0.099, ".1"),
    ):
        assert Q(guard) < Q(bound)
    # Positive inward W. Forward bounds up to b=9/4 and from there to the axis.
    b0 = Q(3, 2)
    b1 = Q(9, 4)
    t = 2 / b0 - 2 / b1
    assert t == Q(4, 9)
    assert Q(".24") * b1**2 / b0**3 == Q(".36")
    assert Q(".36") / 4 == Q(".09")
    assert Q(".09") * t == Q(".04") and 2 * Q(".09") / b1 == Q(".08")
    assert Q(".16") + t * Q(".04") + 2 * Q(".08") / b1 < Q(1, 4)
    # Rates for the scalar variation cone. b, G, |A|, |U|, L, H, C,
    # cG, cA, cU and the sign of U.
    rows = [
        ("1.5", ".25", ".12", ".09", "2.5", 4, 12, 48, 48, 32, 1),
        (2, ".365", ".61", ".61", "2.75", 4, 14, 18, 12, 6, -1),
        ("2.25", ".5", ".18", ".18", "2.75", "4.75", 20, 18, 12, 6, -1),
        ("1.5", ".2", ".15", ".1", "2.5", 4, 12, 32, 24, 13, -1),
    ]
    for row in rows:
        b, g, a, d, L, H, C, cg, ca, cu, sign = map(Q, row)
        m = g / b**2
        assert min(Q(1, 2), Q(1, 2) + (2 - 6 * g) / b**2) >= 6 / C
        assert L < Q(10, 3) < H and 3 * L - 10 + 2 * L / b**2 < 0
        assert 3 * H - 10 + min(0, (2 - (6 + H) * g) * H / b**2) > 0
        assert m * H < 1 and 2 * d <= b * a and C >= H
        T = max(5 * H / 2 - 10, 10 - 5 * L / 2 + m * L**2)
        rg = (C * a / b**3 if sign > 0 else 0) + cg / (ca * b)
        ra = (
            -Q(1, 2)
            + C * (ca / cg) * (a / 2 + d / b if sign > 0 else max(a / 2, d / b)) / b**2
            + ca / (cu * b)
        )
        ru = -1 + m * H + (cu / cg) * d * C / b**2 + cu * d * g / b
        rj = Q(5, 2) - 2 * m * H - (H**2 + C * T) / (b**3 * cg)
        assert max(rg, ra, ru, 0) < rj
    print(
        "PASS overlaps, decreasing-warp estimates, four sets of strict cone inequalities"
    )


def retreat_source():
    source = neg_high_free.solver_source()
    for anchor, replacement in [
        (
            "        if (r.hi() <= -3) {",
            '#include "retreat.hpp"\n        if (r.hi() <= -3) {',
        ),
        (
            "bw = 12 * a.w.r;",
            "bw = (g0 < .09375 && q0 > .58 && q0 < .8 ? 96 : 6) * a.w.r;",
        ),
        ("(g0 < .0625 ? .34 : .42)", "(g0 < .09375 && q0 > .58 && q0 < .8 ? .3 : .39)"),
    ]:
        assert source.count(anchor) == 1
        source = source.replace(anchor, replacement)
    return source


def build(folder, mode):
    if mode == "free":
        return neg_high_free.compile_solver(folder)
    flags = positive.FLAGS.copy()
    exe = folder / mode
    if mode == "retreat":
        source = folder / "retreat.cpp"
        source.write_text(retreat_source())
        flags += ["-I", str(HERE)]
    else:
        source = HERE / "upper.cpp"
        step, weight = MODES[mode]
        flags += upper.MODES["PHASE"] + [
            f"-DPC3461_TWO_STEP={step}",
            f"-DPC3461_TWO_WEIGHT={weight}",
        ]
        if mode == "fall":
            flags.append("-DPC3461_TWO_FALLING")
    subprocess.run(["clang++", *flags, str(source), "-o", str(exe)], check=True)
    return exe


def required(data):
    # Every unresolved tilted interval meeting g<1/4 belongs to a single
    # closed mesh square. Include its edges even if a neighbor passed.
    cells = set()
    for row, runs in data:
        d = row[0]
        for i, j, *rest in runs:
            if i >= 256:
                continue
            assert i + d <= 256 and i % 8 + d <= 8 and j % 8 + d <= 8
            cells.add((i // 8, j // 8))
    assert len(cells) == 960
    return cells


def records(band, data):
    target = (
        required(data)
        if band == "ascending"
        else {(i, j) for i in range(80) for j in range(128)}
    )
    used = set()
    rows = []
    leaves = hits = states = depth = 0
    for line in (HERE / f"{band}.txt").read_text().splitlines():
        mode, *parts = line.split()
        assert mode in (MODES if band == "ascending" else {"free", "retreat"})
        g, h, q, r, n, splits, init, escape, node, end, hit, level, steps = map(
            int, parts
        )
        assert 0 <= g < h <= 128 and 0 <= q < r <= 128
        square = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert used.isdisjoint(square) and square <= target
        used.update(square)
        assert n == 56 * len(square) and min(map(int, parts)) >= 0 and level <= 43
        assert n + splits == init + escape + node + end + hit
        leaves += n + splits
        hits += hit
        states += steps
        depth = max(depth, level)
        rows.append((steps, mode, parts))
    assert used == target, sorted(target - used)[:25]
    print(
        f"PASS {band}, {len(used)} squares, {leaves} leaves, {hits} strict derivatives, {states} states, depth {depth}",
        flush=True,
    )
    return rows


def replay(band, rows, jobs):
    with tempfile.TemporaryDirectory(prefix="pc3461-two-transport-") as folder:
        bins = {
            mode: build(Path(folder), mode) for mode in sorted({r[1] for r in rows})
        }

        def run(row):
            _, mode, parts = row
            raw = subprocess.check_output(
                [str(bins[mode]), "1", *parts[:4], *RANGES[band]], text=True
            )
            if raw.split() != ["PASS", *parts]:
                raise RuntimeError(
                    f"Unexpected {band} replay for {mode} {parts[:4]}: {raw}"
                )

        with ThreadPoolExecutor(jobs) as pool:
            tasks = [pool.submit(run, row) for row in sorted(rows, reverse=True)]
            for i, task in enumerate(as_completed(tasks), 1):
                task.result()
                if i % 50 == 0 or i == len(rows):
                    print(f"Replayed {band} {i}/{len(rows)}", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--records-only", action="store_true", help="skip integrations")
    ap.add_argument("--band", choices=RANGES)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    assert 1 <= args.jobs <= 16
    check_estimates()
    upper.check_cone()
    upper.check_order()
    positive.constants()
    data = positive.read()
    positive.check(data)
    positive.phase_records()
    positive.jet_records(data)
    for band in [args.band] if args.band else RANGES:
        if band == "descending":
            neg_high_free.constants()
            retreat_source()
            more = neg_high_free.records()
            if not args.records_only:
                neg_high_free.replay(more, args.jobs)
        rows = records(band, data)
        if not args.records_only:
            replay(band, rows, args.jobs)
