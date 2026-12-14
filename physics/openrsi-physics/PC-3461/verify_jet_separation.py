"""Replay the low-volume jet separation and vertex bounds in JET_SEPARATION.md."""

from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import ninth_flow
from middle_flow import compile_cpp

PARENT = "baf3f11a36c8c2d099c28bc298befdad4df5082e185eb1e3aa83ac6c6684027b"

# g_max, P_min, P_max, D_max in units of 1/128.  Nonzero N imposes
# 6144*g*g*P <= 1 and 16*N*P*D*D <= 1.  No condition on m.
BOXES = [
    (64, 0, 8, 32, 8),
    (64, 8, 96, 48, 8),
    (64, 96, 128, 32, 16),
    (1, 0, 192, 1, 0),
    (1, 0, 1, 96, 0),
    (96, 0, 1, 8, 0),
]


def source():
    s = ninth_flow.source(8)
    if sha256(s.encode()).hexdigest() != PARENT:
        raise ValueError("Review the changed scalar solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    sub("struct Cover {", "struct Cover {\n  int N = 0;")
    sub("if((96*A*P*D*D).hi()<1.)",
        "if(N && ((6144*B).lo()>1 || (16*N*P*D*D).lo()>1))")
    # The polynomial scalar flow itself is regular when G crosses zero.
    sub("if (q.lo() < 0 || g.lo() < 0 || g.r > .2)",
        "if (q.lo() < 0 || g.r > .2)")
    sub("if (reject(u, A))", """if (r.hi()<0 && (r*r-8*q).lo()>0)
          return true;
        I a1=g*r+q*f;
        if (a1.hi()<0 && (a1*a1-4*sq(g)*g*q).lo()>0)
          return true;
        if (reject(u, A))""")
    pos = s.index("  if (argc != 3)")
    sub(s[pos:], r'''  if (argc != 6) return 2;
  int G = atoi(argv[1]), p = atoi(argv[2]), P = atoi(argv[3]);
  int D = atoi(argv[4]), N = atoi(argv[5]);
  Cover u;
  u.upper = true;
  u.N = N;
  if (!u.cover({I((P+p)/256.,(P-p)/256.), I(D/256.,D/256.), I(G/256.,G/256.)}))
    return 1;
  printf("PASS %ld %ld %ld %ld %ld %d\n", u.count, u.germs,
         u.steps, u.drops, u.cuts, u.depth);
}
''')
    return s


def negative_source():
    """Section 6 uses the same scalar flow with different algebraic cuts."""
    s = source()
    old = "if(N && ((6144*B).lo()>1 || (16*N*P*D*D).lo()>1))"
    if s.count(old) != 1:
        raise ValueError(old)
    return s.replace(old, """if ((524288*B).lo()>1 || (16*N*P*D*D).lo()>1 ||
        (9*P).lo()>2 || ((2*g+D-16*P).lo()>0 && (64*P).hi()<3))""")


def replay(s, boxes):
    with TemporaryDirectory(prefix="pc3461-separation-") as d:
        root = Path(d)
        print("C++ SHA-256", sha256(s.encode()).hexdigest(), flush=True)
        (root / "jets.cpp").write_text(s)
        compile_cpp(root / "jets.cpp", root / "jets")
        for box in boxes:
            result = run([root / "jets", *map(str, box)], text=True, stdout=-1)
            if result.returncode:
                raise RuntimeError(f"Failed {box}: {result.stdout}")
            success, *counts = result.stdout.split()
            nodes, germs, steps, drops, cuts, depth = map(int, counts)
            assert success == "PASS" and min(map(int, counts)) >= 0
            assert nodes == 2 * (drops + cuts) - 1
            assert drops <= germs <= nodes and steps <= 48 * germs
            print(*box, success, *counts, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    replay(source(), BOXES)
    replay(negative_source(), [(128, 0, 32, 512, 2)])


if __name__ == "__main__":
    main()
