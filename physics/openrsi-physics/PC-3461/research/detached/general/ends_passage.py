"""Prove strict derivative signs up to the four vertex passages."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def cells(face, exponent):
    a = Q(1, 2**exponent)
    for j in range(32):
        yield face, a * (32 + j) / 32, a * (33 + j) / 32


def check(binary, cell):
    face, a, b = cell
    t, r = (a + b) / 2, b - a
    assert 0 < r < t and Q(float(t)) == t and Q(float(r)) == r
    output = run(
        [binary],
        input=f"{face} {float(t):.42f} {float(r):.42f}\n",
        check=True,
        text=True,
        capture_output=True,
        timeout=30,
    ).stdout.strip()
    if output in {
        "-1",
        "3",
    }:  # decreasing in t on the small-t ends and in 1/t on the large-t ends
        return 1
    if not output.startswith("fail ") or 4096 * r < t:
        raise ArithmeticError(cell, output)
    return check(binary, (face, a, t)) + check(binary, (face, t, b))


def verify(binary, jobs):
    with ThreadPoolExecutor(jobs) as pool:
        total = 0
        for face, start in enumerate((10, 10, 8, 6)):
            queue = [c for k in range(start + 1, 23) for c in cells(face, k)]
            count = sum(pool.map(lambda c: check(binary, c), queue))
            print(f"Face {face}, 2^-22 to 2^-{start}, {count} leaves", flush=True)
            total += count
        print("PASS", total, "intervals")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "passage"
        run(
            [
                "c++",
                "-O3",
                "-std=c++17",
                "-ffp-contract=off",
                str(Path(__file__).with_suffix(".cpp")),
                "-o",
                str(binary),
            ],
            check=True,
        )
        verify(binary, parser.parse_args().jobs)
