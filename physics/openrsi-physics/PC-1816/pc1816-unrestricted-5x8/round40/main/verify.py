"""Both companion planes on the lower range of the Round 40 spectral region."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1]/"round37")]

import chart as c
from replay import table, check
from strong.supports import require

DOMAIN = (1850, 1850, 725)


def domain():
    require((c.B0, c.B1, c.E0, c.E1) == (F(10047, 1000), F(10147, 1000),
                                          0, F(646, 1000)), "spectral limits")
    # M-L can vanish. Bounds on L and M use their opposite monotonicities
    # in that gap and their common decrease in H.
    require(0 < c.L0 and (2*c.L0+c.E1)**2 <= 1200/c.B1+c.E1**2,
            "lower bound on L")
    require(2*c.M1 > c.E1 and (2*c.M1-c.E1)**2 >= 1200/c.B0+c.E1**2,
            "upper bound on M")
    require(c.L1 > 0 and c.L1**2 >= 300/c.B0 and 0 < c.M0 and c.M0**2 <= 300/c.B1,
            "bounds at a repeated eigenvalue")
    require(0 < c.A0 and c.A0**2 <= 1200/c.B1, "A lower bound")
    require(c.B0**2*c.A0 > 300, "monotonicity of H+A/2")
    # The separate upper proof covers t >= 3/4.
    require(c.B1 <= F(51,5) and c.E1 <= F(11,10) and c.TMAX == F(3,4),
            "overlap with the upper theorem")
    require(0 < 2*c.TMAX < c.R0 < c.T1, "variance and interlacing")
    h,g,d = (F(i,1000) for i in DOMAIN)
    require(min(h,g)**2 >= c.TMAX*(c.T1-c.TMAX), "coupling domain")
    require(2*d >= c.E1+c.TMAX, "diagonal domain")
    print("PASS outer domain for all eigenbases, 0 <= t <=", c.TMAX, flush=True)


def main():
    domain()
    cells = table(HERE, DOMAIN, c.bounds)
    jobs = max(1, int(os.getenv("JOBS", min(10, os.cpu_count() or 1))))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"cover"
        subprocess.run([os.getenv("CXX","c++"), "-std=c++17", "-O3", "-DFAST",
                        str(HERE.parents[1]/"round39"/"cover.cpp"), "-o", str(exe)], check=True)
        # Start the more expensive two-plane cells first.
        items = sorted(cells.items(), key=lambda row:
                       (not row[1][1], row[0][4], -min(row[0][0],row[0][2])))
        with ThreadPoolExecutor(jobs) as pool:
            stats = list(pool.map(lambda item: check(exe, item, c.bounds), items))
    joint, a, b, k, d, e = map(sum, zip(*stats))
    print(f"PASS {len(stats)} cells ({joint} coupled), {a} local leaves, "
          f"{b} joint rows, {k} supports, {d} final leaves ({e} pointwise)")
    print("PASS Round 40 main cover, 0 <= t <= 3/4 including all lower eigenvalue gaps")


if __name__ == "__main__":
    main()
