"""Check the entire determinant-normalized region using both companion planes."""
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

DOMAIN = (1900, 1900, 885)


def domain():
    require((c.L0,c.L1,c.M0,c.M1,c.B0,c.B1) ==
            tuple(F(j,100) for j in (536,546,581,591,942,952)), "spectral limits")
    require(0 < c.L0 < c.L1 < c.M0 < c.M1 < c.B0 < c.B1, "ordering")
    require(0 < c.A0 and c.A0**2 <= 1200/c.B1+c.E0**2, "A lower bound")
    require(c.B0**2*c.A0 > 300, "monotonicity of H+A/2")
    # x+y = A+t < 3(H-t)/2 by Round 38.
    require(3*c.B1-2*c.A0 < 5*c.TMAX < 5*c.R0/2, "range of t")
    require(c.R0 < c.T1 and 0 < c.TMAX < c.R0, "variance and interlacing")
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
                        str(HERE.parent/"cover.cpp"), "-o", str(exe)], check=True)
        # Start the more expensive two-plane cells first.
        items = sorted(cells.items(), key=lambda row:
                       (not row[1][1], row[0][4], -min(row[0][0],row[0][2])))
        with ThreadPoolExecutor(jobs) as pool:
            stats = list(pool.map(lambda item: check(exe, item, c.bounds), items))
    joint, a, b, k, d, e = map(sum, zip(*stats))
    print(f"PASS {len(stats)} cells ({joint} coupled), {a} local leaves, "
          f"{b} joint rows, {k} supports, {d} final leaves ({e} pointwise)")
    print("PASS perpendicular type 3 throughout the Round 39 spectral region")


if __name__ == "__main__":
    main()
