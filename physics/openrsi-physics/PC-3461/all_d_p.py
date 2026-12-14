"""Check the projected derivative on P_0=0. See ALL_D_P.md."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).parent
BASE = "cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3"

# Change columns after evaluating the original state and its two partials.
# I carries a center x and absolute radius r. Varying the initial basis
# changes neither the state enclosure nor the derivative to be tested.
AXIS = """
  if (j.r.lo() > .001) {
    bool low = pair == 2;
    I alpha = low ? j.r / (6 + 3 * j.t) : I(1.);
    I beta = low ? I(-1.) : -j.t / (j.r * (1 - inv(3 + 6 * j.t)));
    if (low)
      e.rel = -1.;
    else if (vertex) {
      if (e.rel >= 0 && j.t.lo() <= .001) {
        I t(0., j.t.mag());
        auto w = initial(N, pair, x, AD(j.r, 1., 0., 0.), AD(t, 0., 1., 0.));
        if (w[2].v.lo() <= 0)
          e.rel = -1.;
        else
          e.rel = (I(e.rel) + v[2].v / (w[2].v * j.r * (1 - inv(3 + 6 * j.t)))).mag();
      } else if (v[2].x.lo() > 0)
        e.rel = ((v[2].u + beta * v[2].v) / v[2].x).mag();
      else
        e.rel = -1.;
    }
    u.r[0] = low ? j.t.r : j.r.r;
    u.r[1] = low ? wide(j.r.r + alpha.mag() * j.t.r)
                 : wide(j.t.r + beta.mag() * j.r.r);
    for (int i = 0; i < 4; i++) {
      I z = alpha * v[i].u + beta * v[i].v;
      e.b[1][i] = low ? v[i].u.x : v[i].v.x;
      e.b[0][i] = z.x;
      I z0 = I(alpha.x) * v[i].u.x + I(beta.x) * v[i].v.x;
      e.e[i] = wide(e.e[i] + u.r[0] * (z0 - z.x).mag());
      e.d[i] = z.r;
    }
  }
"""

ANGULAR = """
constexpr double vm = 1. / 4096;
bool angular(const Box &u) {
  if (!u.vertex || abs(u.c[0] - 1) > .1 || abs(u.c[1] - 1) > .1 ||
      abs(u.c[2]) > .02 || abs(u.c[3] - 1) > .1)
    return false;
  static const MI a = inverseA();
  auto v = u.state(), t = u.tangent();
  VI state{}, tangent{};
  for (int i=0; i<3; i++)
    for (int j=0; j<4; j++) {
      state[i] = state[i] + a[i][j] * (v[j] - double(j != 2));
      tangent[i] = tangent[i] + a[i][j] * t[j];
    }
  double l = max(t[2].lo(), (-t[2]).lo());
  return state[0].mag() <= au && state[1].mag() <= vm && state[2].mag() <= vm &&
         v[2].mag() <= al && l > 0 && tangent[0].mag() <= l &&
         tangent[1].mag() <= l/4 && tangent[2].mag() <= l/4;
}
"""


def source():
    code = (ROOT / "verify_tail_faces.cpp").read_text()
    if sha256(code.encode()).hexdigest() != BASE:
        raise ValueError("The face checker has changed. Review the substitutions.")

    def replace(old, new):
        nonlocal code
        if code.count(old) != 1:
            raise ValueError(old)
        code = code.replace(old, new)

    replace("  // Complete columns", AXIS + "  // Complete columns")
    replace("struct Driver {", ANGULAR + "struct Driver {")
    # At arbitrarily small radial parameter test only exclusion.
    replace(
        "        d.maxrad = dmax;",
        "        d.weak = j.r.lo() <= .001;\n        d.maxrad = dmax;",
    )
    replace("if (!weak && doubleTest(u))", "if (!weak && allowA && angular(u))")
    # Preserve the second column farther before reorthogonalizing.
    replace("if (j == 0 && abs(a) > .35)", "if (i != 1 && j == 0 && abs(a) > .35)")
    replace("if (l < .7)", "if (l < (i == 1 ? .15 : .7))")
    replace("if (nc > 2000000)", "if (nc > 400000)")

    # Both original and shifted exit sections run in all_d_p_vertex.cpp.
    code = (
        code[: code.index("  if (!edges())")]
        + code[code.index("  std::vector<Task> tasks;") :]
    )
    replace("for (int pair = 0; pair < 6;", "for (int pair = 2; pair < 4;")
    replace(
        "for (int i : {8, 10, 12})",
        "for (int i : {8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28})",
    )
    replace("PASS six face sectors", "PASS both P=0 sectors")
    replace("%ld double-end tests", "%ld angular tests")
    return code


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("threads", type=int, nargs="?", default=4)
    args = parser.parse_args()
    opts = [
        "c++",
        "-std=c++20",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-ffp-contract=off",
        "-fno-fast-math",
        "-frounding-math",
        "-pthread",
    ]
    with TemporaryDirectory() as td:
        trial = Path(td) / "projection.cpp"
        trial.write_text(source())
        for p in [ROOT / "all_d_p_vertex.cpp", trial]:
            binary = Path(td) / p.stem
            run([*opts, p, "-o", binary], check=True)
            run([binary, str(args.threads)], check=True)


if __name__ == "__main__":
    main()
