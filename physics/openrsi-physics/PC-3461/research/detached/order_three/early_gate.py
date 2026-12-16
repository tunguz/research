"""Check a closed box in column 51 by shooting from both axes.

The reverse calculation is in zerolimit.py. This is a local example of
the new test, disjoint from the logic that certifies complete squares.
"""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

import flux
import middle
import rowtwo

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent

TEST = r"""
        if (beforeFirst && tracked && flips == 0 && v.lo() > 0 &&
            c.hi() < 0 && u.hi() < 0 && A.lo() > 0 &&
            G.lo() > .8125 && r.hi() < -1.875 && (G*H0).hi() < 1./64) {
          accepted = true;
          printf("PASS at step %d, G > %.6f, b > %.6f, GH < %.6f\n",
                 k, .8125, 1.875, 1./64);
          return NODE;
        }
"""

MAIN = r"""
int main() {
  using namespace one;
  checkEnvironment();
  low=0;
  high=1./256;
  lengthFactor=.315;
  Middle x;
  x.g0=1./2048; x.q0=825./2048;
  x.s=-137469./65536; x.t=-57297./65536;
  Axis box{I(0x1p-21,0x1p-21),I(103./256 + 0x1p-20,0x1p-20),
           I(853408635.*0x1p-30,0x1p-24)};
  beforeFirst=false;
  const int baseline=x.test(box);
  assert(baseline==OPEN);
  Middle y;
  static_cast<Tilt&>(y) = static_cast<Tilt&>(x);
  beforeFirst=true;
  const int result=y.test(box);
  assert(result==NODE && accepted);
}
"""


def example():
    src = rowtwo.solver().split("int main(")[0]
    marker = '#include "middle_return.hpp"'
    assert src.count(marker) == 1
    src = src.replace(
        "struct Middle : Test {",
        "bool accepted=false, beforeFirst=false; struct Middle : Test {",
    )
    src = src.replace(marker, TEST + marker) + MAIN
    with tempfile.TemporaryDirectory(prefix="order-three-contact-") as tmp:
        exe = Path(tmp) / "gate"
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
            cwd=HERE,
            input=src,
            text=True,
            check=True,
        )
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, choices=range(1, 33), default=4, metavar="N")
    args = p.parse_args()
    flux.constants()
    for name in ("outer", "sides", "strip"):
        flux.records(name)
    subprocess.run(
        [sys.executable, "-B", "zerolimit.py", "--jobs", str(args.jobs)],
        cwd=HERE,
        check=True,
    )
    example()
