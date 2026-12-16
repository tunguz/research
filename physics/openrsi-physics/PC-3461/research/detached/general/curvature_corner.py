"""Fixed curvature on the g=0 face as the smaller positive jet vanishes."""

import argparse
from pathlib import Path
import subprocess
import tempfile

import curvature_extremes


def source():
    s = curvature_extremes.source()

    def patch(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(f"Missing or ambiguous anchor {old!r}")
        s = s.replace(old, new)

    patch("if (a < 0x1p-12) continue;", "if (a >= 0x1p-12) continue;")
    patch(
        "if (nA || !nD || tasks.size() != 148)", "if (!nA || nD || tasks.size() != 18)"
    )
    patch("PASS fixed curvature direction g=0", "PASS g=0 small-ratio sectors")
    # The larger block uses the fast tangent cone until the L face.
    patch("au = .03125", "au = .0625")
    patch("al = 1. / 2048", "al = 1. / 512")
    patch("I(al / 2, al / 2)", "I(al * (2*j+17) / 16, al / 16)")
    patch("if (false)", "if (!edges())")
    patch("u.r = {d.r, av, av, l.r};", "u.r = {d.r, 0x1p-9, 0x1p-8, l.r};")
    patch("d[1] <= av && d[2] <= av", "d[1] <= 0x1p-9 && d[2] <= 0x1p-8")
    patch("au / 8, au / 8", "au / 32, au / 32")
    patch("int j = -1; j < 8", "int j = -8; j < 32")
    patch("d.weak = low;", "d.weak = low || j >= 12;")
    patch("d.allowA = false; d.weak", "d.allowA = true; d.weak")
    patch("if (i || j)", "if (i != 3 || j)")
    patch("low = I(low - t[0]).lo();", "low = (I(low) - t[3]).lo();")
    patch(
        "low > 0 && t[1] <= as * low &&\n         t[2] <= as * low && u.rel >= 0 && u.rel <= ar * low;",
        """low > 0 && t[0] <= .25 * low &&
         t[1] <= .0625 * low && t[2] <= .0625 * low;""",
    )
    # On that exit use the tangent with the flow direction removed.
    patch(
        "u.s = {1., as, as, ar * al};\n  v.rel = ar;",
        "u.s = {1., .625, .625, 0.};\n  v.rel = -1.;",
    )
    patch(
        "if (!d.run(u))\n      return false;",
        """if (!d.run(u)) {
      std::printf("edge fail %d steps %ld\\n",j,d.n);
      return false;
    }""",
    )
    patch(
        "std::vector<Task> tasks;",
        'std::puts("PASS fast cone exits."); std::fflush(stdout);\n  std::vector<Task> tasks;',
    )
    patch("c.budget = 1100;", "c.budget = 950;")
    patch("x = .375;\n            n = 30;", "x = .25;\n            n = 40;")
    patch("x = .5;\n            n = 34;", "x = .375;\n            n = 46;")
    # Order the state frame as the sheared column and the radial column.
    patch(
        "u.r[1] = wide(j.t.r + abs(slope.x)*j.r.r);",
        """if (slope.x == 0.) {
    u.r[1] = j.t.r;
  } else {
    u.r[0] = wide(j.t.r / abs(slope.x));
    u.r[1] = wide(j.r.r + u.r[0]);
  }""",
    )
    patch("e.b[1][i] = v[i].v.x;", "e.b[1][i] = slope.x == 0. ? v[i].v.x : v[i].u.x;")
    patch("shear.r*j.r.r", "shear.r*u.r[0]")
    patch(
        "*splitratio = j.r.r * norm(e.b[0]) / (1.e-60 + j.t.r * norm(e.b[1]));",
        "*splitratio = j.r.r / (2.e-13+j.t.r*4.);",
    )
    patch(
        "for (int i : {8, 10, 12})",
        "for (int i : {8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20})",
    )
    patch("10 * j.t.x + .0002", "8 * j.t.x + .003")
    patch(
        "if (ur > 0.015 * res && ur < 30 * res",
        "if (ur > 0.015 * res && ur < 1.8 * res",
    )
    return s


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--source", action="store_true")
    args = parser.parse_args()
    if args.source:
        print(source())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "vertex"
            subprocess.run(
                [
                    "clang++",
                    "-x",
                    "c++",
                    "-",
                    "-std=c++20",
                    "-O3",
                    "-ffp-contract=off",
                    "-fno-fast-math",
                    "-frounding-math",
                    "-pthread",
                    "-o",
                    str(path),
                ],
                text=True,
                input=source(),
                check=True,
            )
            subprocess.run([str(path), str(args.jobs)], check=True)
