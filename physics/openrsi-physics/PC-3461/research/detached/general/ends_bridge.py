"""Check both C branches from 1/8 to 2^-20 in absolute distance from t=1."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def intervals(k):
    # Exact dyadic partition, approximately geometric inside each octave.
    # Use slightly shorter relative intervals close to the double end.
    ratio = 144 if k >= 15 else 120 if k >= 9 else 108
    a = 4096
    while a < 8192:
        b = min(8192, a + a // ratio)
        for sign in (-1, 1):
            yield sign, Q(a, 4096 << k), Q(b, 4096 << k)
        a = b


def check(binary, cell):
    sign, a, b = cell
    c, r = 1 + sign * (a + b) / 2, b - a
    assert 0 < r < abs(c - 1) and 0 < a < b
    assert Q(float(c)) == c and Q(float(r)) == r
    result = run(
        [binary],
        input=f"{float(c):.48f} {float(r):.48f}\n",
        check=True,
        text=True,
        capture_output=True,
        timeout=30,
    )
    code = result.stdout.strip()
    if code in {str(sign), str(sign + 4)}:
        return 1
    if not code.startswith("fail ") or r * 2048 < a:
        raise ArithmeticError((cell, code))
    m = (a + b) / 2
    return check(binary, (sign, a, m)) + check(binary, (sign, m, b))


def verify(binary, jobs):
    accepted = seeds = 0
    with ThreadPoolExecutor(jobs) as pool:
        for k in range(20, 3, -1):
            cells = list(intervals(k))
            for sign in (-1, 1):
                end = Q(1, 1 << k)
                for s, a, b in cells:
                    if s == sign:
                        assert end == a
                        end = b
                assert end == Q(2, 1 << k)
            count = sum(pool.map(lambda cell: check(binary, cell), cells))
            seeds += len(cells)
            accepted += count
            print(f"Both signs 2^-{k} to 2^-{k-1}: {count} leaves", flush=True)
    print("PASS", accepted, "intervals,", accepted - seeds, "bisections")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--jobs", type=int, default=4)
    opt = args.parse_args()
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
