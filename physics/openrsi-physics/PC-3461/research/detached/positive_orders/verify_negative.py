"""Check the order-one negative-sign proof. See negative.md."""

import argparse
from fractions import Fraction as Q
from pathlib import Path
from math import inf, nextafter
import re
import subprocess
import sys
import tempfile

import sympy as sp

import verify_one

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import verify_zero_faces as faces

if not __debug__:
    raise RuntimeError("Use Python assertions")


def flux():
    # Q0 is Q itself, r is Q_x, f and b are derivatives of log G and log P.
    Q0, r, f, b, g, L, J = sp.symbols("Q0 r f b g L J")
    h1 = 2 * g - 2 + L
    h2 = 2 * g - L + J
    C = 6 * g - 2
    quadratic = f * f + f * b + b * b
    energy = r * (2 * f + b) - Q0 * quadratic - 2 * h1 - h2
    q_uxx = 2 * (h1 - r * f) + (h2 - r * b)
    assert sp.expand(q_uxx + Q0 * quadratic + energy) == 0
    assert sp.expand(C - h1 - h2 - (2 * g - J)) == 0
    assert sp.expand(-h1 - 2 * h2 - (2 - 6 * g + L - 2 * J)) == 0
    Z = r - Q0 * (f + 2 * b)
    Z_x = C - h1 - 2 * h2
    J_x = -(f + 2 * b) * J
    assert sp.expand(Z_x - (L - 2 * J)) == 0
    assert sp.expand(2 * Z * Z_x + 4 * (r * J + Q0 * J_x) - 2 * L * Z) == 0
    print("PASS log concavity and both flux identities")


def constants():
    flux()
    # The warp cutoff and central flux comparison in axis_warp.md.
    a = Q(7, 10)
    assert 6 * a - 2 == Q(11, 5) > 2
    L = 1 / (8 * a**3)
    assert L == Q(125, 343) < 2 * a
    assert 6 * a - 2 - L > Q(9, 5)
    assert Q(10, 7) ** 5 > Q(8, 7) ** 13
    assert (1 + Q(9, 10) / (2 * a**3)) ** 10 < Q(13, 5) ** 9
    assert Q(7, 8) * 128 == 112
    assert Q(9, 4) + 4 - 6 * Q(7, 8) < 2 * Q(7, 8) ** 3
    # Initial log-scale variation, for both choices of Cauchy radius.
    t = Q(1, 1024)
    dG = 1 + t + 24 * Q(1, 8) ** 2 / (1 - Q(1, 8))
    assert 6 * t * dG / (1 - 8 * t) ** 2 < Q(1, 100)
    assert 6 * t * Q(5, 4) * 256 / (1 - 8 * t) ** 2 < 2
    assert Q(2.8284) ** 2 < 8
    assert Q(nextafter(2.78, inf)) > Q(278, 100)
    assert Q(nextafter(0.996, inf)) > Q(996, 1000)
    assert Q(nextafter(0.60, inf)) > Q(3, 5)
    assert Q(nextafter(0.24, -inf)) < Q(6, 25)
    assert Q(nextafter(0.18, -inf)) < Q(9, 50)
    print("PASS upper bound on the selected warp and both initial scale estimates")

    # H=GP, S=H_s. The principal five-dimensional block is uncoupled in C.
    faces.position()
    faces.extended()

    def read(path, size):
        ref = f"constexpr int C[{size}][{size}] ="
        expr = path.read_text().split(ref)[1].split(";")[0]
        row = list(map(int, re.findall(r"-?\d+", expr)))
        assert len(row) == size**2
        return [row[i : i + size] for i in range(0, len(row), size)]

    M = read(HERE.parent / "zero_faces.cpp", 6)
    C = read(HERE / "negative.hpp", 5)
    assert C == [row[:5] for row in M[:5]]
    assert M[5][:5] == [0] * 5 and all(row[5] == 0 for row in M[:5])
    print("PASS five-dimensional quadratic form matches the verified principal block")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only", action="store_true", help="skip adaptive integrations"
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 16
    verify_one.check_constants()
    constants()
    rows = verify_one.check_records(HERE / "negative.txt", 112)
    if args.records_only:
        return
    with tempfile.TemporaryDirectory(prefix="pc3461-negative-") as d:
        exe = Path(d) / "negative"
        flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread -DPC3461_ONE_NEGATIVE".split()
        subprocess.run(
            ["clang++", *flags, str(HERE / "one.cpp"), "-o", str(exe)], check=True
        )
        for inputs, expected in rows:
            result = subprocess.check_output(
                [str(exe), str(args.jobs), *inputs, "0", ".00390625"], text=True
            ).strip()
            print(result, flush=True)
            if result != expected:
                raise RuntimeError("Subdivision differs from record, inspect result")


if __name__ == "__main__":
    main()
