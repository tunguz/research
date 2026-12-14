"""Two-sided exclusions relative to the double-end volume."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import gap
from middle_flow import compile_cpp, read_counts
from collections import Counter


def source(lower):
    s = gap.source()
    i = s.index("        if (cone(u, c))")
    s = s[:i] + s[s.index("        if (maximum(u.r)", i) :]
    i = s.index("    if ((m * X * root(t))")
    j = s.index("    if (depth0 >= 55", i)
    s = (
        s[:i]
        + """
    I td=sq(1-2*m)*(1-m)/(2*m*m*m);
    I d = t - td;
    if (d.hi() < 1./1024) {
      ++cut;
      return true;
    }
    try {
      I a=logarithm(affine(t,m)/(X*root(t)))/(-logarithm(t));
      if ((d-16*square(square(a))).hi()<1./1024) {
        ++cut;
        return true;
      }
    } catch (Bad &) {}
    if (test(a, c, 0)) return true;
"""
        + s[j:]
    )
    i = s.index("  if (argc != 4)")
    s = (
        s[:i]
        + """
  if (argc!=3) return 2;
  int i=std::atoi(argv[1]), j=std::atoi(argv[2]);
  if(i<10 || i>=40 || j<51 || j>=64) return 2;
  Input box{I((i+.5)/16,.03125),I((j+.5)/1024,1./2048),I(7./16,1./1024)};
  Test test;
"""
        + s[s.index("  bool ok = test.cover(box);", i) :]
    )
    if lower:
        # The first two alternatives use the result of gap_strip.py.
        start = s.index("    if (d.hi() < 1./1024)")
        end = s.index("    if (test(a, c, 0))", start)
        s = (
            s[:start]
            + """
    try {
      I angle=logarithm(affine(t,m)/(X*root(t)))/(-logarithm(t));
      I u=square(square(angle));
      if (lowerAbs(angle)>=23./128 || (d-5*u).hi()<=-1./512 ||
          (d-10*u).lo()>-1./1024) {
        ++cut;
        return true;
      }
    } catch (Bad &) {}
"""
            + s[end:]
        )
    return s


def replay(jobs, lower):
    with TemporaryDirectory(prefix="pc3461-gap-upper-") as temp:
        base = Path(temp)
        path, binary = base / "up.cpp", base / "up"
        path.write_text(source(lower))
        compile_cpp(path, binary)

        def check(ij):
            r = run([binary, *map(str, ij)], text=True, stdout=-1)
            if r.returncode:
                raise RuntimeError((ij, r.stdout))
            row = read_counts(r.stdout)
            if row["good"] != 0:
                raise RuntimeError((ij, r.stdout))
            print(*ij, row["cells"], row["steps"], flush=True)
            return ij, row

        tiles = [
            (i, j)
            for j in [55, 54, 56, 63, 53, 52, 51, *range(57, 63)]
            for i in range(10, 40)
        ]
        with ThreadPoolExecutor(jobs) as pool:
            rows = dict(pool.map(check, tiles))
        if set(rows) != {(i, j) for i in range(10, 40) for j in range(51, 64)}:
            raise RuntimeError("Incomplete cover")
        total = sum(rows.values(), Counter())
        print(
            "PASS lower" if lower else "PASS upper",
            len(rows),
            total["cells"],
            total["steps"],
            max(r["depth"] for r in rows.values()),
        )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--side", choices=["lower", "upper", "both"], default="both")
    args = parser.parse_args()
    if args.side != "lower":
        replay(args.jobs, False)
    if args.side != "upper":
        replay(args.jobs, True)
