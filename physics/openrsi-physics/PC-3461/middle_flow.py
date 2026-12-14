"""Replay the intermediate-band certificate in MIDDLE_FLOW.md."""

from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from os import environ
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def source():
    data = (HERE / "verify_tail_faces.cpp").read_bytes()
    assert (
        sha256(data).hexdigest()
        == "cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3"
    )
    original = data.decode()

    def section(first, last):
        start = original.index(first)
        return original[start : original.index(last, start)]

    # R, p, L, H, J. Fixed k=1, vertex=true in the notation
    # of the source, so its third coordinate is always the unshifted L.
    s = section("#include <algorithm>", "  // Integrate (delta log L)")
    s += "  out.rel = -1.;\n  return out;\n}\n"
    s += section("// Frame selection", "Box step(")
    s = s.replace(
        "  if (!u.dmode || abs(u.c[2]) + abs(u.c[3]) > .15 || !frameD(w.b))\n    ", "  "
    )
    s += section("Box split(", "bool doubleTest")
    s = s.replace(", 4>", ", 5>").replace(" < 4;", " < 5;")
    s = s.replace("j == 0 && abs(a) > .35", "j == 0 && i > 2 && abs(a) > .35")
    s = s.replace("if (l < .7)", "if (l < (i<=2?.24:.7))")
    s = s.replace("bool vertex = false", "bool vertex = true")
    s = s.replace("Acc x[7]", "Acc x[9]")
    s = s.replace(
        "x[6].prod(b[0], c[3]);",
        """x[6].prod(b[0], c[3]);
      x[7].prod(b[4], c[1]);
      x[8].prod(b[4], c[3]);""",
    )
    s = s.replace("Acc r, p, l, b;", "Acc r, p, l, b, jv;")
    s = s.replace(
        "    double f = h / (n + 1);",
        """    r.add(-.25, a[n][4]);
    b.add(.5, a[n][4]);
    jv.add(-1., x[7]);
    jv.add(-1., x[8]);
    double f = h / (n + 1);
    a[n + 1][4] = jv.finish(f, u);""",
    )
    s = s.replace(
        "    term(3, 1, x, 0, y, 3);",
        """    term(3, 1, x, 0, y, 3);
    term(4, 1, x, 4, y, 1);
    term(4, 1, x, 4, y, 3);""",
    )
    s = s.replace(
        "    b[3] += x.b[2];",
        """    b[3] += x.b[2];
    a[0] += x.a[4] / 4;
    b[0] += x.b[4] / 4;
    a[3] += x.a[4] / 2;
    b[3] += x.b[4] / 2;""",
    )
    # Here dmode disables tangent tests after loss of the tangent cone.
    s = s.replace(
        "  bool vertex = u.vertex;",
        "  assert(u.k == 1 && u.vertex );\n  bool vertex = true;",
    )
    s = s.replace(
        "  if (!(dl > tiny))\n    throw Bad{};",
        """  if (u.dmode || !(dl > tiny) || maximum(w.s)>6*dl) {
    w.dmode=true;
    w.s={1.,0.,0.,0.,0.};
    w.check();
    return w;
  }""",
    )
    # Reuse the axis recurrences. w carries a third first partial, not
    # the mixed face derivative. Pass the inward jets directly.
    a = section("struct AD {", "template <class D> using J4")
    a = a.replace(
        "a.w * b.x + a.x * b.w + a.u * b.v + a.v * b.u", "a.w * b.x + a.x * b.w"
    )
    a = a.replace("(2 * a.u * a.v * d - a.w)", "(-a.w)")
    a = a.replace("(a.w - 2 * a.u * a.v * d * d)", "a.w")
    a += """struct Drop{};
template<class D> std::array<D,5> initial(int N, double x, D X, D T0, D m) {
  assert(10 <= N && N <= 120);
  D g0=m*X*root(T0), P=2*m*(1-m)/(X*X);
  D r = 1., K = 8*m*m*m*(1-m)*(1-m)*(1-2*m), D0 = K/(2*g0*P);
"""
    a += section("  D g[124]", "  return convert(pair")
    a = a.replace(
        "// Uniform polynomial weights |x| + eta |x_r| + eta |x_t| + eta^2 |x_rt|",
        "// Weight each first partial equally.",
    )
    a = a.replace("eta = 0x1p-5", "eta = 0x1p-14")
    a = a.replace("eta * eta * v.w.mag()", "eta * v.w.mag()")
    a = a.replace("err / (eta * eta)", "err / eta")
    a = a.replace("  double gt, qt;", "  double gt, qt, yt;").replace(
        "    double yt = wide", "    yt = wide"
    )
    a += """  D ys{},ws{};
  for(int i=0;i<=N;i++){
    ys=ys+Y[i]; ws=ws+W[i];
  }
  grow(ys,yt); grow(ws,wtW);
  D q = root(2*x*qs), R = rs/(2*q), V = q*ds/(2*x*gs);
  D B = x*qs*ys/(2*gs), C = x*qs*q*ws/4;
  D L = 2-2*gs+2*B+4*R*V-2*V*V;
  if constexpr(std::is_same_v<D,AD>){
    if(gs.x.lo()>=1||L.x.hi()<=0||(gs.x*gs.x*gs.x*L.x-m.x*m.x*m.x*(2-2*m.x)).lo()>0) throw Drop{};
  }
  D H = (2*(C+(4*R-V)*B)-2*(L-1)*V)/L;
  return {R,3*V+H,L,H,K/(gs*gs*gs*L*L)};
}
"""
    return s + a + (HERE / "middle_flow.cpp").read_text()


FLAGS = "-std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()


def tiles():
    # Adjacent dyadic boxes in X, t and m. The order affects scheduling only.
    boxes = [
        (i, j, k)
        for j in range(6, 16)
        for i in range(2, 32 if j < 8 else 28)
        for k in range(1 if j < 8 else 4)
    ]
    assert len(set(boxes)) == len(boxes) == 892
    first = [(15, 6), (14, 7), (13, 8), (12, 10), (13, 9), (7, 15), (8, 15)]
    return sorted(boxes, key=lambda box: box[:2] not in first)


def compile_cpp(path, binary):
    run([environ.get("CXX", "clang++"), *FLAGS, path, "-o", binary], check=True)


def read_counts(line):
    fields = line.split()
    names = "cells depth failed good exclusions cut germs steps".split()
    if fields[::2] != names or len(fields) != 16:
        raise ValueError(line)
    r = Counter(dict(zip(names, map(int, fields[1::2]))))
    if r["failed"] or r["cells"] <= 0 or r["cells"] % 2 != 1:
        raise ValueError(line)
    return r


def report(results):
    assert set(results) == set(tiles())
    for j in range(6, 16):
        group = [r for (i, y, k), r in results.items() if y == j]
        total = sum(group, Counter())
        leaves = (total["cells"] + len(group)) // 2
        print(
            f"t in [{j}/16,{j + 1}/16]  {len(group)} tiles  {leaves} leaves  "
            f"{total['steps']} flow tests  max depth {max(r['depth'] for r in group)}"
        )
    print(f"PASS  {len(results)} tiles  no unresolved boxes")


def direction_source():
    core, entry = source().split("int main(")
    assert entry.startswith("int argc")
    return core + (HERE / "middle_direction.cpp").read_text()


def replay(jobs, only_direction=False):
    with TemporaryDirectory(prefix="pc3461-middle-") as folder:
        base = Path(folder)
        cone = base / "cone"
        compile_cpp(HERE / "mid_cone.cpp", cone)
        run([cone], check=True)
        path, binary = base / "flow.cpp", base / "flow"
        path.write_text(direction_source())
        compile_cpp(path, binary)

        def check(tile):
            r = run([binary, *map(str, tile)], text=True, stdout=-1)
            if r.returncode:
                raise RuntimeError(
                    f"Unresolved tile {tile} (exit {r.returncode})\n{r.stdout}"
                )
            return tile, read_counts(r.stdout)

        with ThreadPoolExecutor(jobs) as pool:
            directions = dict(pool.map(check, [(j,) for j in range(1, 8)]))
            assert len(directions) == 7
            counts = sum(directions.values(), Counter())
            print(
                f"PASS  7 exterior tiles  {(counts['cells'] + 7) // 2} leaves",
                flush=True,
            )
            if only_direction:
                return
            path.write_text(source())
            compile_cpp(path, binary)
            report(dict(pool.map(check, tiles())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--jobs", type=int, default=8, help="number of parallel workers"
    )
    parser.add_argument(
        "--source", type=Path, help="write the C++ source for inspection and exit"
    )
    parser.add_argument(
        "--exterior",
        action="store_true",
        help="check only the cone prerequisites and lower-volume direction exclusion",
    )
    args = parser.parse_args()
    if args.source:
        with args.source.open("x") as out:
            out.write(direction_source() if args.exterior else source())
    else:
        replay(args.jobs, args.exterior)
