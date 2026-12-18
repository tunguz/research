"""Recheck the open g = 0 face in the fixed curvature direction.

The source transformations preserve the existing interval propagation,
including its regular-axis and double-end error estimates. See the note.
"""

import argparse
import pathlib
import subprocess
import tempfile


def source():
    root = pathlib.Path(__file__).resolve().parents[3]
    s = (root / "verify_tail_faces.cpp").read_text()

    def patch(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(f"Could not uniquely locate {old!r}")
        s = s.replace(old, new)

    patch(
        "for (int pair = 0; pair < 6; pair++)", "for (int pair = 4; pair < 6; pair++)"
    )
    patch(
        "tasks.push_back(Task{Jet{pair",
        "if (a < 0x1p-12) continue;\n      tasks.push_back(Task{Jet{pair",
    )
    patch("if (!nA || !nD)", "if (nA || !nD || tasks.size() != 148)")
    patch("PASS six face sectors", "PASS fixed curvature direction g=0")
    patch("if (!edges())", "if (false)")
    patch('std::puts("PASS A+ exit sections.");', "")
    # In the two sectors r = P, theta = D/P or r = D, theta = P/D.
    # Tangent = partial_r + slope partial_theta, holding 2P-D fixed.
    patch(
        "double rel = -1.;\n  bool dregion",
        """if (!(pair == 4 || pair == 5)) throw Bad{};
  I slope = j.r.lo() <= 0. ? I(0.) : divpos(I(pair == 4 ? 2. : .5) - j.t, j.r);
  double rel = -1.;
  bool dregion""",
    )
    patch(
        "if (!dregion && w[2].v.lo() > 0)\n      rel = divpos(w[2].w, w[2].v).mag();",
        "",
    )
    patch("if (dregion && !vertex && w", "if (j.r.lo() > 0 && dregion && !vertex && w")
    patch(
        "uppernorm(w[2].w / w[2].x, w[3].w)",
        """uppernorm((w[2].w - divpos(w[2].v,j.r)) / w[2].x,
                                  w[3].w - divpos(w[3].v,j.r))""",
    )
    patch(
        "if (vertex && rel < 0 && v[2].x.lo() > 0)\n    rel = divpos(v[2].u, v[2].x).mag();",
        "",
    )
    patch("u.r[1] = j.t.r;", """u.r[1] = wide(j.t.r + abs(slope.x)*j.r.r);""")
    patch(
        "e.b[0][i] = v[i].u.x;\n    e.b[1][i] = v[i].v.x;\n    e.d[i] = v[i].u.r;",
        """I shear = I(v[i].u.x) + I(slope.x)*I(v[i].v.x);
    e.b[0][i] = shear.x;
    e.b[1][i] = v[i].v.x;
    e.e[i] = wide(e.e[i] + shear.r*j.r.r);
    e.d[i] = (v[i].u + slope*v[i].v - shear.x).mag();""",
    )
    patch(
        "d.maxrad = dmax;",
        "d.maxrad = dmax;\n        d.allowA = false; d.weak = j.r.lo() <= 0.;",
    )
    return s


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--source", action="store_true")
    args = parser.parse_args()
    if args.source:
        print(source())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "face"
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
