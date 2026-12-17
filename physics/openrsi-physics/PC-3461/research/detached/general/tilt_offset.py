"""Verify the limiting offset signs on closed face intervals. See tilt_offset.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


# Dyadic intervals only. Domain, expected sign and initial subdivision count.
def ranges():
    yield 0, Q(13, 4), Q(7, 2), "-", 8
    yield 0, Q(7, 2), Q(15, 4), "convex", 8
    yield 0, Q(15, 4), Q(4), "+", 8
    # Strict signs immediately bracketing the unique turn.
    yield 0, Q(7335, 2048), Q(7337, 2048), "-", 1
    yield 0, Q(7339, 2048), Q(7341, 2048), "+", 1
    for i in range(-10, 6):
        yield 0, Q(2) ** i, (
            min(Q(2) ** (i + 1), Q(13, 4)) if i == 1 else Q(2) ** (i + 1)
        ), ("-" if i < 2 else "+"), (32 if i == 1 else 64)
    yield 0, Q(64), Q(128), "+", 256
    yield 0, Q(128), Q(256), "+", 256
    for i in range(-10, -1):
        yield 1, Q(2) ** i, Q(2) ** (i + 1), "-", 64
    yield 1, Q(1, 2), Q(3, 4), "-", 64
    yield 1, Q(3, 4), Q(7, 8), "-", 64
    yield 1, Q(9, 8), Q(5, 4), "+", 64
    yield 1, Q(5, 4), Q(3, 2), "+", 64
    yield 1, Q(3, 2), Q(2), "+", 64
    yield 1, Q(2), Q(4), "+", 128
    yield 1, Q(4), Q(8), "+", 256
    for i in (3, 4, 5):
        yield 1, Q(2) ** i, Q(2) ** (i + 1), "+", 512


def check(binary, cell):
    f, a, b, goal = cell
    t, r = (a + b) / 2, b - a
    assert 0 < r < t and Q(float(t)) == t and Q(float(r)) == r
    output = run(
        [binary],
        input=f"{f} {float(t):.30f} {float(r):.30f}\n",
        check=True,
        text=True,
        capture_output=True,
        timeout=30,
    ).stdout.strip()
    if output in {"-": {"-1", "3"}, "+": {"1", "5"}, "convex": {"3", "4", "5"}}[goal]:
        return True
    if not output.startswith("fail ") or r * 2**16 < t:
        raise ArithmeticError((cell, output))
    return False


def verify(binary, jobs):
    queue = []
    for f, a, b, goal, n in ranges():
        assert a < b
        h = (b - a) / n
        queue.extend((f, a + i * h, a + (i + 1) * h, goal) for i in range(n))
    total = len(queue)
    accepted = split = 0
    with ThreadPoolExecutor(jobs) as pool:
        while queue:
            more = []
            for cell, good in zip(queue, pool.map(lambda c: check(binary, c), queue)):
                if good:
                    accepted += 1
                else:
                    f, a, b, goal = cell
                    mid = (a + b) / 2
                    more.extend([(f, a, mid, goal), (f, mid, b, goal)])
                    split += 1
            print("Accepted", accepted, "still to check", len(more), flush=True)
            queue = more
    assert accepted == total + split
    print("PASS", accepted, "intervals,", split, "bisections")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    opt = parser.parse_args()
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "check"
        run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-ffp-contract=off",
                str(Path(__file__).with_suffix(".cpp")),
                "-o",
                str(binary),
            ],
            check=True,
        )
        verify(binary, opt.jobs)
