"""Order-one positive-sign extension. See README.md."""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

import verify_one

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Use assertions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only", action="store_true", help="skip adaptive integration"
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 16
    verify_one.check_constants()
    assert Q(1, 2) == Q(64, 128)
    assert Q(85, 128) < Q(2, 3) < Q(86, 128)
    low = ".0009765625"
    high = ".00390625"
    assert Q(float(low)) == Q(1, 1024)
    assert Q(float(high)) == Q(1, 256)
    rows = verify_one.check_records(HERE / "positive.txt", 64, 86)
    if args.records_only:
        return
    with tempfile.TemporaryDirectory(prefix="pc3461-positive-") as d:
        exe = Path(d) / "positive"
        flags = (
            "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math "
            "-pthread -DPC3461_ONE_POSITIVE"
        ).split()
        subprocess.run(
            ["clang++", *flags, str(HERE / "one.cpp"), "-o", str(exe)], check=True
        )
        for inputs, expected in rows:
            result = subprocess.check_output(
                [str(exe), str(args.jobs), *inputs, low, high], text=True
            ).strip()
            print(result, flush=True)
            if result != expected:
                raise RuntimeError("Subdivision differs from record, inspect result")


if __name__ == "__main__":
    main()
