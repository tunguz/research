"""Recheck the second row of the fine order-three flux cover."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

import flux
import middle
import rowone

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent
COLUMNS = set(range(35, 100)) - {70}
DEEP = set(range(82, 88))


def solver():
    """Share the row-one proof tests and allow smaller panels or deeper splits."""
    src = rowone.solver()
    for old, new in [
        ("one::lengthFactor <= .31", "one::lengthFactor <= .315"),
        ("if (n >= 48)", "if (n >= 55)"),
    ]:
        if src.count(old) != 1:
            raise ValueError(f"Check source at {old}")
        src = src.replace(old, new)
    return src


def records(bottom=False):
    assert tuple(Q(float(x)) for x in flux.NARROW) == (Q(1, 256), Q(1, 128))
    assert tuple(Q(float(x)) for x in flux.BOTTOM) == (0, Q(1, 256))
    name = "lowmid" if bottom else "rowtwo"
    panels = {}
    leaves = tests = states = depth = 0
    for line in (HERE / (name + ".txt")).read_text().splitlines():
        parent, scale, step, weight, qweight, *data = line.split()
        j, m = int(parent), int(scale)
        assert 26 <= j < 124 and m in (1, 2, 4, 8, 16)
        assert Q(0) < Q(float(step)) <= Q(0.315)
        assert 0 < Q(weight) <= 8192 and 0 < Q(float(qweight)) <= 8
        # A clipped slope contributes at most 128 times half a mesh width.
        assert 2 * 128 * Q(1, 256 * m) == Q(1, m) <= 1
        vals = list(map(int, data))
        a, b, c, d, roots, splits, bound, escape, node, cap, hit, level, work = vals
        assert min(vals) >= 0 and (a, b) == (2 * m, 3 * m)
        assert j * m <= c < d <= (j + 1) * m
        assert roots == 56 * (b - a) * (d - c)
        assert roots + splits == bound + escape + node + cap + hit
        assert level <= 55 and work <= 200 * (roots + 2 * splits)
        assert max(256 * m, 49 * 64) * 2**level < 2**53
        panels.setdefault((2, j), []).append(
            (Q(c, m), Q(d, m), step, weight, qweight, m, data)
        )
        leaves += roots + splits
        tests += hit
        states += work
        depth = max(depth, level)
    for (_, j), part in panels.items():
        if bottom:
            assert len(part) == (4 if j in (115, 116) else 1)
        else:
            assert len(part) == (16 if j in DEEP else 1)
        next_q = Q(j)
        for lo, hi, *_ in sorted(part):
            assert lo == next_q < hi
            next_q = hi
        assert next_q == j + 1
    if bottom:
        assert set(panels) == {(2, j) for j in range(81, 120)}
        assert (leaves, tests, states, depth) == (8662759, 2071234, 970748321, 33)
    else:
        assert set(panels) == {(2, j) for j in COLUMNS}
        assert (leaves, tests, states, depth) == (18559466, 5312984, 2703986492, 33)
    print(
        f"PASS {name}, {len(panels)} squares, {sum(map(len, panels.values()))} panels, "
        f"{leaves} leaves, {tests} strict tests, {states} states, depth {depth}",
        flush=True,
    )
    return panels


def replay(rows, jobs, interval=flux.NARROW):
    with tempfile.TemporaryDirectory(prefix="three-row-two-") as tmp:
        exe = Path(tmp) / "solver"
        subprocess.run(
            [
                "clang++",
                *middle.FLAGS,
                *flux.FLAGS["edge"],
                "-x",
                "c++",
                "-",
                "-o",
                exe,
            ],
            input=solver(),
            text=True,
            cwd=HERE,
            check=True,
        )

        def run(panel):
            _, _, step, weight, qweight, m, data = panel
            result = subprocess.check_output(
                [
                    exe,
                    "1",
                    *data[:4],
                    *interval,
                    step,
                    weight,
                    qweight,
                    str(128 * m),
                ],
                text=True,
            )
            if result.split() != ["PASS", *data]:
                raise RuntimeError(f"Check weighted panel {data[:4]}, got {result}")

        panels = [p for part in rows.values() for p in part]
        with ThreadPoolExecutor(jobs) as pool:
            work = [
                pool.submit(run, p)
                for p in sorted(panels, key=lambda x: -int(x[-1][-1]))
            ]
            for i, task in enumerate(as_completed(work), 1):
                task.result()
                if i % 10 == 0 or i == len(work):
                    print(f"Replayed weighted panels {i}/{len(work)}", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--records-only", action="store_true")
    p.add_argument("--jobs", type=int, choices=range(1, 33), default=8)
    args = p.parse_args()
    flux.constants()
    for name in ("outer", "sides", "strip"):
        flux.records(name)
    rows = records()
    lower = records(bottom=True)
    if not args.records_only:
        replay(rows, args.jobs)
        replay(lower, args.jobs, flux.BOTTOM)
