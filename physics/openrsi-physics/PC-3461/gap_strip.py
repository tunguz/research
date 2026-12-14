"""Enclose the unresolved strip around the limiting volume at D."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import floor_ext
import gap
from middle_flow import compile_cpp


def build(directory):
    floor_ext.build(directory)
    source = (directory / "floor_ext.cpp").read_text()
    g = gap.source()

    def part(x, y):
        i = g.index(x)
        return g[i : g.index(y, i)]

    pos = source.index("struct Extension {")
    source = (
        source[:pos]
        + part("I square(I", "I expSmall(")
        + part("I affine(I", "I direction(I")
        + """
bool inStrip(I X, I t, I m) {
   try {
      I td=sq(1-2*m)*(1-m)/(2*m*m*m);
      I c=logarithm(affine(t,m)/(X*root(t)))/(-logarithm(t));
      I u=square(square(c)), delta=t-td;
      return c.mag() < 23./128 && (delta-5*u).lo()>-1./512;
   } catch (Bad &) {return false;}
}
"""
        + source[pos:]
    )
    pos = source.index("    double p = X.r / X.x")
    source = (
        source[:pos]
        + """
    if (inStrip(X,t,m)) {
        ++bound;
        return true;
    }
"""
        + source[pos:]
    )
    source = source.replace("k < 64", "k < 88")
    pos = source.index("  if (j < 8 ||")
    source = (
        source[:pos]
        + """
  if (j < 51 || j >= 64 || i < 10 || i >= 40)
    return 2;
  int scale = 4;
  double delta = 1./2048, left = j/1024.;
"""
        + source[source.index("  Extension f;", pos) :]
    )
    path = directory / "strip.cpp"
    path.write_text(source)
    binary = directory / "strip"
    compile_cpp(path, binary)
    return binary


def replay(jobs):
    with TemporaryDirectory(prefix="pc3461-strip-") as temp:
        binary = build(Path(temp))

        def check(ij):
            i, j = ij
            r = run([binary, str(i), str(j)], text=True, stdout=-1)
            if r.returncode:
                raise RuntimeError((ij, r.stdout))
            row = tuple(map(int, r.stdout.split()))
            if len(row) != 9 or row[:2] != ij or row[2] + 1 != 2 * (row[5] + row[6]):
                raise RuntimeError(row)
            if row[2] > 10000:
                print("heavy", *row, flush=True)
            return row

        tiles = [
            (i, j)
            for j in [63, 51, 52, 53, 54, 55, *range(56, 63)]
            for i in range(10, 40)
        ]
        with ThreadPoolExecutor(jobs) as pool:
            rows = list(pool.map(check, tiles))
        if set(r[:2] for r in rows) != {
            (i, j) for i in range(10, 40) for j in range(51, 64)
        }:
            raise RuntimeError("Incomplete cover")
        print(
            "PASS strip",
            len(rows),
            [sum(col) for col in list(zip(*rows))[2:7]],
            max(r[7] for r in rows),
            max(r[8] for r in rows),
        )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    replay(parser.parse_args().jobs)
