"""Exclude the outer X ranges below t=1/8 and the outer directions below t=1/16."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import floor_ext
from middle_flow import compile_cpp


def build(directory):
    floor_ext.build(directory)
    source = (directory / "floor_ext.cpp").read_text()
    pos = source.index("    double p = X.r / X.x")
    source = (
        source[:pos]
        + """
    // Dyadic X and t endpoints are exact. At the two X faces we also
    // run the direction test if t is below 1/16.
    if (X.x-X.r >= .625 && X.x+X.r <= 2.5) {
      I a=root(root(root(root(t)))), r=a*a*a, r3=r*r*r;
      if (t.x-t.r >= .0625 ||
          (((r-g).hi()<0 || (2*(r-g)*(P*r3-g)-D*r).hi()<0) &&
           (2*(1-g*r)*(P-g*r3)-D*r3).lo()>0)) {
        ++bound;
        return true;
      }
    }
"""
        + source[pos:]
    )
    pos = source.index("  if (j < 8 ||")
    source = (
        source[:pos]
        + """
  if (j < 12 || j >= 32 || i < 1 || i >= 52)
    return 2;
  int scale = 1;
  double delta = 1./512, left = j/256.;
"""
        + source[source.index("  Extension f;", pos) :]
    )
    path = directory / "exterior.cpp"
    path.write_text(source)
    binary = directory / "exterior"
    compile_cpp(path, binary)
    return binary


def replay(jobs):
    with TemporaryDirectory(prefix="pc3461-exterior-") as temp:
        binary = build(Path(temp))

        def check(ij):
            i, j = ij
            result = run([binary, str(i), str(j)], text=True, stdout=-1)
            if result.returncode:
                raise RuntimeError((ij, result.stdout))
            row = tuple(map(int, result.stdout.split()))
            if len(row) != 9 or row[:2] != ij or row[2] + 1 != 2 * (row[5] + row[6]):
                raise RuntimeError(row)
            return row

        tiles = [
            (i, j)
            for j in [15, 14, 13, 12, *range(16, 32)]
            for i in [6, 3, 4, 5, 7, 2, 1, *range(8, 52)]
        ]
        with ThreadPoolExecutor(jobs) as pool:
            rows = list(pool.map(check, tiles))
        if set(r[:2] for r in rows) != {
            (i, j) for i in range(1, 52) for j in range(12, 32)
        }:
            raise RuntimeError("Incomplete cover")
        print(
            "PASS exterior",
            len(rows),
            [sum(col) for col in list(zip(*rows))[2:7]],
            max(r[7] for r in rows),
            max(r[8] for r in rows),
        )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    replay(parser.parse_args().jobs)
