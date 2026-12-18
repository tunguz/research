"""Order three, local tilt panels in rows three and four. See sharp.md."""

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
BAND = (".00390625", ".0078125")
# Fine-grid units are 1/2048. Each stripe covers 16 adjacent fine squares.
SCALE = 16
DOMAINS = {4: range(78, 88), 3: range(74, 82)}
TOTALS = {
    3: (2605804, 820884, 427252517, 28),
    4: (1282480, 378802, 187586697, 29),
}


def driver():
    """Change the grid, slope estimates and solver parameters only."""
    text = (HERE / "middle.cpp").read_text()
    for old, new, n in [
        (
            "constexpr double lengthFactor = .31, wWeight = 24;",
            "double lengthFactor, wWeight;",
            1,
        ),
        ("i < 30;", "i < 40;", 1),
        ("double h = 1. / 4096;", "double h = 1. / 16384;", 1),
        ("std::round(x * 2048.) / 2048.", "std::round(x * 65536.) / 65536.", 1),
        ("g1 <= 128", "g1 <= 2048", 1),
        ("q1 <= 128", "q1 <= 2048", 1),
        (".5) / 128, 1. / 256)", ".5) / 2048, 1. / 4096)", 2),
        ("if (n >= 48)", "if (n >= 55)", 1),
        (
            "assert(argc == 8);",
            """assert(argc == 10);
  one::wWeight = atof(argv[8]);
  one::lengthFactor = atof(argv[9]);
  assert(0 < one::lengthFactor && one::lengthFactor <= .31);
  assert(0 < one::wWeight && one::wWeight <= 4096);""",
            1,
        ),
    ]:
        if text.count(old) != n:
            raise RuntimeError(f"Unexpected solver source around {old!r}")
        text = text.replace(old, new)
    return text


def build(exe):
    subprocess.run(
        ["clang++", *middle.FLAGS, *flux.FLAGS["edge"], "-x", "c++", "-", "-o", exe],
        input=driver(),
        text=True,
        cwd=HERE,
        check=True,
    )


def stats(rows):
    leaves = tests = work = depth = 0
    for _, _, data in rows:
        leaves += data[4] + data[5]
        tests += data[-3]
        depth = max(depth, data[-2])
        work += data[-1]
    return leaves, tests, work, depth


def records(i=4):
    name = "sharp" if i == 4 else "sharp3"
    js = DOMAINS[i]
    assert tuple(Q(float(x)) for x in BAND) == (Q(1, 256), Q(1, 128))
    assert BAND == flux.NARROW
    assert 128 * SCALE == 2048
    assert 2 * 128 * Q(1, 4096) == Q(1, 16) < 1
    seen = set()
    rows = []
    for line in (HERE / (name + ".txt")).read_text().splitlines():
        weight, step, *counter = line.split()
        data = tuple(map(int, counter))
        a, b, j, k, roots, splits, bound, escape, node, cap, hit, level, work = data
        assert (
            a == i * SCALE and b == (i + 1) * SCALE and j // SCALE in js and k == j + 1
        )
        assert j not in seen
        seen.add(j)
        assert (weight, step) == (
            ("384", "0.27")
            if i == 3
            else ("768", "0.28") if 83 <= j // SCALE <= 85 else ("512", "0.29")
        )
        assert roots == SCALE * 56 and min(data) >= 0
        assert bound + escape + node + cap + hit == roots + splits
        # Even attributing every split to one coordinate, all midpoints,
        # radii and endpoints are exact dyadics on the recorded trees.
        assert (4096 * 2**level).bit_length() <= 53
        assert (49 * 64 * 2**level).bit_length() <= 53
        assert level <= 55 and work <= 200 * (roots + 2 * splits)
        rows.append((weight, step, data))
    assert seen == {j * SCALE + k for j in js for k in range(SCALE)}
    assert stats(rows) == TOTALS[i]
    leaves, tests, work, depth = stats(rows)
    print(
        f"PASS {name}, {len(js)} squares, {len(rows)} stripes, {leaves} leaves, "
        f"{tests} strict tests, {work} states, depth {depth}",
        flush=True,
    )
    return rows


def covered():
    """Return only fully covered parent squares."""
    return {(4, data[2] // SCALE) for _, _, data in records()}


def covered3():
    """The adjoining row-three subset, with its own records."""
    return {(3, data[2] // SCALE) for _, _, data in records(3)}


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="pc3461-sharp-") as tmp:
        exe = Path(tmp) / "sharp"
        build(exe)

        def run(row):
            weight, step, data = row
            got = subprocess.check_output(
                [exe, "1", *map(str, data[:4]), *BAND, weight, step], text=True
            ).split()
            if got != ["PASS", *map(str, data)]:
                raise RuntimeError(f"Different result in stripe {data[2]}: {got}")

        with ThreadPoolExecutor(jobs) as pool:
            tasks = [
                pool.submit(run, row) for row in sorted(rows, key=lambda r: -r[2][-1])
            ]
            for n, task in enumerate(as_completed(tasks), 1):
                task.result()
                if n % 16 == 0 or n == len(tasks):
                    print(f"Replayed sharp {n}/{len(tasks)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records-only", action="store_true")
    parser.add_argument(
        "--jobs", type=int, default=5, choices=range(1, 33), metavar="N"
    )
    args = parser.parse_args()
    flux.constants()
    # Edge mode uses the full-band parameter confinement, with independent
    # axis selection. No other derivative cover is needed for these stripes.
    for name in ("outer", "sides", "strip"):
        flux.records(name)
    rows = records() + records(3)
    if not args.records_only:
        replay(rows, args.jobs)
