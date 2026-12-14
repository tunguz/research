"""Replay the extended floor for ordinary axis coordinates."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import floor
from middle_flow import compile_cpp


def build(directory):
    floor.build(directory)
    core = (directory / "floor.cpp").read_text().split("struct Floor {")[0]
    pos = core.index("  D r=1., K=")
    core = (
        core[:pos]
        + """  D r=1.,P=2*m*(1-m)/(X*X),g0=m*X*root(T0),D0=2*m*(1-m)*(1-2*m)*X/root(T0);
"""
        + core[core.index("  D g[124]", pos) :]
    )
    path = directory / "floor_ext.cpp"
    path.write_text(core + Path(__file__).with_suffix(".cpp").read_text())
    binary = directory / "floor_ext"
    compile_cpp(path, binary)
    return binary


def replay(jobs, last, first):
    with TemporaryDirectory(prefix="pc3461-ext-") as temp:
        binary = build(Path(temp))

        def check(ij):
            i, j = ij
            result = run([binary, str(i), str(j)], text=True, check=True, stdout=-1)
            row = tuple(map(int, result.stdout.split()))
            assert row[:2] == ij and len(row) == 9
            return row

        with ThreadPoolExecutor(jobs) as pool:
            for j in range(first, last):
                scale = 1 if j < 12 else 8
                tiles = [
                    (i * scale + k, j)
                    for k in range(scale)
                    for i in [6, 3, 4, 5, 7, 2, 1, *range(8, 52)]
                ]
                rows = list(pool.map(check, tiles))
                assert set(r[:2] for r in rows) == {
                    (i, j) for i in range(scale, 52 * scale)
                }
                print(
                    "PASS",
                    j,
                    [sum(col) for col in list(zip(*rows))[2:7]],
                    max(r[7] for r in rows),
                    flush=True,
                )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--last", type=int, choices=range(9, 15), default=14)
    parser.add_argument("--first", type=int, choices=range(8, 14), default=8)
    args = parser.parse_args()
    assert args.first < args.last
    replay(args.jobs, args.last, args.first)
