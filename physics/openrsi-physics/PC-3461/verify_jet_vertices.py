"""Isolate each vertex with the two smaller jets in [0,2^-20]."""

from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import verify_jet_separation as parent

# Endpoints of the dominant jet in units of 1/512.
BOXES = [
    ("P", 0, 1299),
    ("P", 1303, 1408),
    ("D", 0, 789),
    ("D", 793, 2048),
    ("g", 0, 508),
]


def source():
    s = parent.source()
    if sha256(s.encode()).hexdigest() != (
        "3535dd4d1721d84f7e4981487d8aadb2931c662c7359e368b9762212c9d1224c"
    ):
        raise ValueError("Review the changed scalar parent")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    def section(a, b, body):
        start = s.index(a)
        stop = s.index(b, start)
        sub(s[start:stop], body)

    # The new polynomial system in (1,R,G,F,Y,S) has frozen first slot.
    # The same scalar germ is converted in I and AD before forming a box.
    sub("return {x*qs,rs,gs,ds/x,ys,x*qs*ws};", """D w=root(x*qs);
  return {1.,rs/w,gs,w*ds/x,x*qs*ys,w*x*qs*ws};""")
    section("    term(0,1,x,0,y,1);", "  }\n  void linear", """    term(1,6,x,0,y,2);
    term(1,.5,x,1,y,1);
    term(2,1,x,0,y,3);
    term(3,1,x,0,y,4);
    term(3,.5,x,1,y,3);
    term(4,1,x,2,y,5);
    term(4,1,x,1,y,4);
    term(5,1.5,x,1,y,5);
    term(5,10,x,0,y,4);
""")
    sub("Acc x[6]{};", "Acc x[7]{};")
    section("      x[0].prod(b[0], c[1]);", "  Abs tail, all, top;", """      x[0].prod(b[1], c[1]);
      x[1].prod(b[0], c[2]);
      x[2].prod(b[0], c[3]);
      x[3].prod(b[0], c[4]);
      x[4].prod(b[2], c[5]);
      x[4].prod(b[1], c[4]);
      x[5].prod(b[1], c[5]);
      x[6].prod(b[1], c[3]);
    }
    Acc R,S,Y;
    R.add(6,x[1]);
    R.add(-2,a[n][0]);
    R.add(-.5,x[0]);
    S.add(-1.5,x[5]);
    S.add(-10,x[3]);
    Y.add(1,x[3]);
    Y.add(.5,x[6]);
    double f = h / (n + 1);
    a[n+1][0]=T{};
    a[n+1][1]=R.finish(f,u);
    a[n+1][2]=x[2].finish(f,u);
    a[n+1][3]=Y.finish(f,u);
    a[n+1][4]=x[4].finish(f,u);
    a[n+1][5]=S.finish(f,u);
  }
""")
    sub("k < 48", "k < 128")
    section("        double d =", "        u = enclose", "        double h=.1875;\n")
    section("  if (argc != 6)", "  printf(\"PASS", """  if (argc != 4) return 2;
  int a=atoi(argv[2]), b=atoi(argv[3]);
  I small(0x1p-21,0x1p-21), large((a+b)/1024.,(b-a)/1024.);
  I P=small, D=small, g=small;
  switch (argv[1][0]) {
    case 'P': P=large; break;
    case 'D': D=large; break;
    case 'g': g=large; break;
    default: return 2;
  }
  Cover u;
  u.upper = true;
  if (!u.cover({P,D,g})) return 1;
""")
    return s


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with TemporaryDirectory(prefix="pc3461-vertex-jets-") as d:
        root = Path(d)
        s = source()
        print("C++ SHA-256", sha256(s.encode()).hexdigest(), flush=True)
        (root / "jets.cpp").write_text(s)
        compile_cpp(root / "jets.cpp", root / "jets")
        for box in BOXES:
            result = run([root / "jets", *map(str, box)], text=True, stdout=-1)
            if result.returncode:
                raise RuntimeError(f"Failed {box}: {result.stdout}")
            success, *counts = result.stdout.split()
            nodes, germs, steps, drops, cuts, depth = map(int, counts)
            assert success == "PASS" and min(map(int, counts)) >= 0
            assert nodes == 2 * (drops + cuts) - 1
            assert drops <= germs <= nodes and steps <= 128 * germs
            print(*box, success, *counts, flush=True)


if __name__ == "__main__":
    main()
