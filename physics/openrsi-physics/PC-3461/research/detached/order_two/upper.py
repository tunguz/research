"""Replay the upper angular proof at order two. See upper.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "positive_orders"))
from verify_one import check_constants

if not __debug__:
    raise RuntimeError("Enable assertions")

BANDS = {
    "top": (".03125", ".041601"),
    "middle": (".015625", ".03125"),
}
MODES = {
    "PASS": [],
    "SHORT": ["-DPC3461_UPPER_EARLY", "-DPC3461_UPPER_PHASE", "-DPC3461_UPPER_SHORT"],
    "EARLY": ["-DPC3461_UPPER_EARLY"],
    "PHASE": ["-DPC3461_UPPER_EARLY", "-DPC3461_UPPER_PHASE"],
}


def check_order():
    m = Q(12, 41)
    k = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    assert k == Q(197641728, 4750104241)
    lower = k * (1 - Q(5, 41) ** 2 / 80)
    assert lower == Q(332173981728, 7984925229121)
    assert Q(float(BANDS["middle"][0])) == Q(1, 64)
    assert Q(float(BANDS["middle"][1])) == Q(float(BANDS["top"][0])) == Q(1, 32)
    assert lower < Q(float(BANDS["top"][1])) < k
    assert Q(85, 128) < Q(2, 3) < Q(86, 128)
    assert Q(64, 128) == Q(1, 2)
    assert Q(5, 4) ** 2 * 9 > 10
    assert 1 + Q(6, 5) + Q(6, 5) ** 2 / 2 + Q(6, 5) ** 3 / 6 > Q(16, 5)
    assert 2 / (1 - Q(11, 16)) == Q(32, 5)
    print("PASS order-two resonance, overlap, phase step and grid")


def check_cone():
    A, D, G = Q(".15"), Q(".14"), Q(".545")
    assert Q(0.229) < Q(".23")
    assert Q(0.149) < A and Q(0.139) < D and Q(0.54) < Q(".55")
    assert Q(1, 3) + Q(9, 4) ** 2 / 24 < G
    assert Q(".55") * Q(9, 8) ** 6 < Q("1.12")
    x = Q(4, 9)
    assert x - x**2 / 2 + x**3 / 6 < Q(".37")
    assert D + (G * Q("1.12") / 2 - D) * Q(".37") < Q(".21")
    assert A + (Q(".21") - A) * Q(2, 9) < Q(1, 6)
    assert Q(9, 4) ** 3 / 8 > 6 * Q(".23")
    assert 18 * Q(9, 4) ** 2 / (Q(9, 4) ** 2 + 4) > 10
    for b, L, H, a, d, cg, ca, cu in (
        (Q(9, 4), Q(23, 8), Q(9, 2), Q(".23"), Q(".23"), 36, 32, 14),
        (Q(2), Q(11, 4), Q(19, 4), A, D, 60, 54, 25),
    ):
        m = Q(1, 24) + Q(1, 3) / b**2
        assert 3 * L - 10 + 2 * L / b**2 < 0
        assert 3 * H - 10 - H * ((6 + H) / 24 + H / (3 * b**2)) > 0
        assert 2 * d <= b * a and m * H < 1
        t = max(Q(5, 2) * H - 10, 10 - Q(5, 2) * L + m * L**2)
        rg = 24 * a / b**3 + Q(cg, ca) / b
        ra = -Q(1, 2) + 24 * Q(ca, cg) * max(a / 2, d / b) / b**2 + Q(ca, cu) / b
        ru = -1 + m * H + Q(cu, cg) * d * (H + 24) / b**2 + cu * d / 4
        rj = Q(5, 2) - 2 * H * m - (H * H + 24 * t) / (b**3 * cg)
        assert max(rg, ra, ru) < Q("1.05") < rj
    print("PASS both early sections, persistence and variation inequalities")


def records(band):
    covered = set()
    rows = []
    leaves = hits = states = depth = 0
    for line in (HERE / f"upper_{band}.txt").read_text().splitlines():
        mode, *numbers = line.split()
        assert mode in MODES
        g, h, q, r, roots, split, bound, escape, node, cap, hit, level, work = map(
            int, numbers
        )
        assert 0 <= g < h <= 64 and 0 <= q < r <= 86
        cells = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert covered.isdisjoint(cells)
        covered.update(cells)
        assert roots == 56 * len(cells)
        assert min(split, bound, escape, node, cap, hit, level, work) >= 0
        assert level <= 43 and roots + split == bound + escape + node + cap + hit
        leaves += roots + split
        hits += hit
        states += work
        depth = max(level, depth)
        rows.append((mode, numbers))
    assert len(covered) == 64 * 86
    print(
        "PASS",
        band,
        len(covered),
        "squares,",
        leaves,
        "leaves,",
        hits,
        "tangents,",
        states,
        "states, maximum depth",
        depth,
        flush=True,
    )
    return rows


def replay(band, rows, jobs):
    with tempfile.TemporaryDirectory(prefix="pc3461-upper-") as folder:
        executables = {}
        for mode in sorted(set(row[0] for row in rows)):
            exe = Path(folder) / mode
            flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
            subprocess.run(
                [
                    "clang++",
                    *flags,
                    *MODES[mode],
                    str(HERE / "upper.cpp"),
                    "-o",
                    str(exe),
                ],
                check=True,
            )
            executables[mode] = exe

        def run(item):
            mode, numbers = item
            command = [str(executables[mode]), "1", *numbers[:4], *BANDS[band]]
            result = subprocess.check_output(command, text=True).strip()
            if result.split() != ["PASS", *numbers]:
                raise RuntimeError(
                    f"Subdivision changed for {band} {mode} {numbers[:4]}: {result}"
                )
            print(mode, *numbers, flush=True)

        # Longest recorded runs first to avoid a serial tail.
        with ThreadPoolExecutor(jobs) as pool:
            futures = [
                pool.submit(run, item)
                for item in sorted(rows, key=lambda item: -int(item[1][-1]))
            ]
            for future in as_completed(futures):
                future.result()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--band", choices=list(BANDS))
    p.add_argument(
        "--records-only",
        action="store_true",
        help="check constants and recorded coverage, skip interval integration",
    )
    args = p.parse_args()
    assert 1 <= args.jobs <= 64
    check_constants()
    check_order()
    check_cone()
    for band in [args.band] if args.band else BANDS:
        rows = records(band)
        if not args.records_only:
            replay(band, rows, args.jobs)


if __name__ == "__main__":
    main()
