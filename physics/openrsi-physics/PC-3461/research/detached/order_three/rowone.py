"""Order three at 1/256 <= K <= 1/128, row one of the flux cover."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

import flux
import middle

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent


def solver():
    """Use the Edge integration and change the tilt, grid and splitting choices."""
    source = (HERE / "middle.cpp").read_text()
    for old, new, count in [
        (
            "constexpr double lengthFactor = .31, wWeight = 24;",
            "double lengthFactor, wWeight, qWeight; int cutoff;",
            1,
        ),
        ("bq = a.q.r * (1 + abs(t))", "bq = qWeight * a.q.r * (1 + abs(t))", 1),
        ("i < 30;", "i < 40;", 1),
        ("double h = 1. / 4096;", "double h = 1. / 16384;", 1),
        ("std::round(x * 2048.) / 2048.", "std::round(x * 65536.) / 65536.", 1),
        ("g1 <= 128", "g1 <= cutoff", 1),
        ("q1 <= 128", "q1 <= cutoff", 1),
        (".5) / 128, 1. / 256)", ".5) / cutoff, .5 / cutoff)", 2),
        (
            "assert(argc == 8);",
            """assert(argc == 12);
  one::lengthFactor = atof(argv[8]);
  one::wWeight = atof(argv[9]);
  one::qWeight = atof(argv[10]);
  one::cutoff = atoi(argv[11]);
  assert(one::lengthFactor > 0 && one::lengthFactor <= .31);
  assert(one::wWeight > 0 && one::qWeight > 0);
  assert(one::cutoff >= 128 && one::cutoff <= 2048 &&
         !(one::cutoff & (one::cutoff - 1)));""",
            1,
        ),
    ]:
        if source.count(old) != count:
            raise RuntimeError(f"Check source around {old!r}")
        source = source.replace(old, new)
    return source


def settings(j):
    # Values entered as strings match the command line consumed by the solver.
    for stop, params in (
        (54, ("0.31", "5", "0.875", 1)),
        (64, ("0.31", "12", "0.625", 2)),
        (68, ("0.308", "32", "0.625", 4)),
        (71, ("0.305", "92", "0.625", 8)),
        (75, ("0.29", "180", "0.625", 8)),
        (80, ("0.285", "348", "0.625", 16)),
    ):
        if j <= stop:
            return params
    raise ValueError(j)


def records():
    assert tuple(Q(float(x)) for x in flux.NARROW) == (Q(1, 256), Q(1, 128))
    rows = {}
    totals = [0, 0, 0, 0]
    for line in (HERE / "rowone.txt").read_text().splitlines():
        column, step, weight, qweight, scale, *data = line.split()
        j, m = int(column), int(scale)
        assert m in (1, 2, 4, 8, 16)
        assert 41 <= j <= 80 and (1, j) not in rows
        assert (step, weight, qweight, m) == settings(j)
        assert 0 < Q(float(step)) <= Q(0.31)
        assert 0 < int(weight) <= 1024 and 0 < Q(float(qweight)) <= 2
        # The two clipped contributions have combined magnitude at most 1/m.
        assert 2 * 128 * Q(1, 256 * m) == Q(1, m) <= 1
        values = list(map(int, data))
        assert values[:4] == [m, 2 * m, j * m, (j + 1) * m]
        roots, splits, bound, escape, node, cap, hit, depth, work = values[4:]
        assert min(values) >= 0 and roots == 56 * m * m
        assert roots + splits == bound + escape + node + cap + hit
        assert depth <= 48 and work <= 200 * (roots + 2 * splits)
        # Maximal integer numerator of any bisected g, q or z endpoint.
        assert max(256 * m, 49 * 64) * 2**depth < 2**53
        totals[0] += roots + splits
        totals[1] += hit
        totals[2] += work
        totals[3] = max(depth, totals[3])
        rows[1, j] = step, weight, qweight, m, data
    assert set(rows) == {(1, j) for j in range(41, 81)}
    assert sum(int(data[4]) for *_, data in rows.values()) == 103376
    assert totals == [4593464, 1026305, 533245484, 31]
    print(
        f"PASS row one, {len(rows)} squares, {totals[0]} leaves, "
        f"{totals[1]} strict tests, {totals[2]} states, depth {totals[3]}",
        flush=True,
    )
    return rows


def covered():
    """Original unit squares whose whole w interval has passed."""
    return set(records())


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="three-row-one-") as temp:
        exe = Path(temp) / "solver"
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

        def run(row):
            step, weight, qweight, m, data = row
            result = subprocess.check_output(
                [
                    exe,
                    "1",
                    *data[:4],
                    *flux.NARROW,
                    step,
                    weight,
                    qweight,
                    str(128 * m),
                ],
                text=True,
            )
            if result.split() != ["PASS", *data]:
                raise RuntimeError(f"Check row-one panel {data[:4]}, got {result}")

        with ThreadPoolExecutor(jobs) as pool:
            pending = [
                pool.submit(run, row)
                for row in sorted(rows.values(), key=lambda x: -int(x[-1][-1]))
            ]
            for i, future in enumerate(as_completed(pending), 1):
                future.result()
                print(f"Replayed row one {i}/{len(pending)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--jobs", type=int, choices=range(1, 33), default=8, metavar="N"
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument(
        "--sample", action="store_true", help="replay one square per configuration"
    )
    args = parser.parse_args()
    flux.constants()
    for name in ("outer", "sides", "strip"):
        flux.records(name)
    rows = records()
    if args.sample:
        rows = {(1, j): rows[1, j] for j in [41, 63, 67, 70, 72, 80]}
        assert len({row[:4] for row in rows.values()}) == 6
    if not args.records_only:
        replay(rows, args.jobs)
