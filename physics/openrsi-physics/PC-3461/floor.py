"""Replay the axis-volume floor proof in FLOOR.md."""

from pathlib import Path
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
from subprocess import run
from middle_flow import source, compile_cpp

here = Path(__file__).parent


def build(directory):
    s = source().split("struct Test {")[0]

    def change(start, end, repl):
        nonlocal s
        s = s[: s.index(start)] + repl + s[s.index(end, s.index(start)) :]

    s = s.replace(", 5>", ", 6>").replace("< 5;", "< 6;")
    change(
        "  void bilinear(",
        "};\nconstexpr int deg",
        """  void bilinear(double, const Abs &x, const Abs &y) {
    term(0,1,x,0,y,1);
    term(1,6,x,0,y,2);
    term(2,1,x,0,y,3);
    term(3,1,x,0,y,4);
    term(4,1,x,2,y,5);
    term(5,2,x,1,y,5);
    term(5,10,x,0,y,4);
  }
  void linear(double, const Abs &x) {
    a[1]+=2*x.a[0];
    b[1]+=2*x.b[0];
  }
""",
    )
    change(
        "    Acc x[9]",
        "  }\n  Abs tail",
        """    Acc x[6]{};
    for (int j = 0; j <= n; j++) {
      auto &b = a[j], &c = a[n - j];
      x[0].prod(b[0], c[1]);
      x[1].prod(b[0], c[2]);
      x[2].prod(b[0], c[3]);
      x[3].prod(b[0], c[4]);
      x[4].prod(b[2], c[5]);
      x[5].prod(b[1], c[5]);
    }
    Acc R,S;
    R.add(6,x[1]);
    R.add(-2,a[n][0]);
    S.add(-2,x[5]);
    S.add(-10,x[3]);
    double f = h / (n + 1);
    for(int j : {0,2,3,4}) a[n+1][j]=x[j].finish(f,u);
    a[n+1][1]=R.finish(f,u);
    a[n+1][5]=S.finish(f,u);
""",
    )
    change(
        "  D g0=m*X",
        "  D g[124]",
        """  D r=1., K=8*m*m*m*(1-m)*(1-m)*(1-2*m), P=X, D0=T0, g0=K/(2*P*D0);
""",
    )
    change(
        "  D q = root(2*x*qs)",
        "struct Input",
        """  return {x*qs,rs,gs,ds/x,ys,x*qs*ws};
}
""",
    )
    change("  if (dir == 1)", "  double best", "")
    s = s.replace("std::array<D,5>", "std::array<D,6>").replace(
        "int dir, int N", "int, int N"
    )
    s = s.replace("  bool vertex = true;", "")
    s += (here / "floor.cpp").read_text()
    path = directory / "floor.cpp"
    path.write_text(s)
    compile_cpp(path, directory / "floor")
    return directory / "floor"


def replay(jobs):
    with TemporaryDirectory(prefix="pc3461-floor-") as temp:
        binary = build(Path(temp))

        def check(i):
            r = run([binary, str(i)], check=True, stdout=-1, text=True)
            print(r.stdout.strip(), flush=True)
            fields = r.stdout.split()
            assert int(fields[0]) == i
            assert fields[1::2] == "count germs steps drop bound depth maxs".split()
            return tuple(map(int, fields[2::2]))

        with ThreadPoolExecutor(jobs) as pool:
            rows = list(pool.map(check, [-4, -3, -5, *range(-12, -5), *range(-2, 3)]))
        print(
            "PASS", [sum(col) for col in list(zip(*rows))[:5]], max(r[-2] for r in rows)
        )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    replay(parser.parse_args().jobs)
