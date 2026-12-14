"""Reintegrate the negative-direction panels away from the vertices in G_PANEL.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import micro_x
import negative_jets
import trijet
from middle_flow import compile_cpp


def source():
    axis = micro_x.source(4)
    flow = negative_jets.outer()
    pressure = Path(__file__).with_name("volume_w.cpp").read_text()
    for part, digest in (
        (axis, "ec155557c69f904dbe1eff6b94b081c7964d2574aceaac7548b51814c7969cc0"),
        (flow, "97a52d7b708b522034da0d0024a66e6218fe86a4650e8cf152abd5cca3093a9a"),
        (pressure, "2641852b7249cca9b250d6522fdb118a6809c69ecca0d3c987ed1cad751ed793"),
    ):
        if sha256(part.encode()).hexdigest() != digest:
            raise ValueError("Review changed parent code")

    # Use the order-30 axis expansion and subdivision routine of MICRO_X
    # with the six-variable transport and the conditional W estimate.
    cut = "Box advance(Box u, double h);"
    s = (
        flow[: flow.index("struct Input {")]
        + axis[axis.index("struct Input {") : axis.index(cut)].replace("< 5;", "< 6;")
        + flow[flow.index(cut) : flow.index("bool cone(")]
        + pressure
        + flow[
            flow.index("  auto [dr, Gt, da, dl, dw, dn]") : flow.index("struct Test {")
        ]
        + axis[
            axis.index("struct Test {") : axis.index("  double step(const Box")
        ].replace("< 5;", "< 6;")
        + flow[flow.index("  double step(const Box") : flow.index("  bool solve(Box")]
        + axis[axis.index("  bool solve(Box") :]
    )

    def sub(a, b):
        nonlocal s
        if s.count(a) != 1:
            raise ValueError(a)
        s = s.replace(a, b)

    def splice(left, right, replacement):
        nonlocal s
        a = s.index(left)
        s = s[:a] + replacement + s[s.index(right, a) :]

    # The input slots are now D (possibly sheared), g and P.
    sub("P (possibly sheared), g and D", "D (possibly sheared), g and P")
    splice(
        "  I P0 = sh.eval(in)",
        "  u.w = {u.slope",
        """  I D0 = sh.eval(in), G0 = in.L, P0 = in.J;
  (void)t;
  Box u{};
  I Rg(1.,1.);
  I dg=G0*Rg, dp=P0*(1-Rg);
  u.slope={-D0-sh.a*dg-sh.b*dp,dg,dp};
""",
    )
    sub(
        "P = R.point(sh.center(in)), D = R.point(D0.x)",
        "D = R.point(sh.center(in)), P = R.point(P0.x)",
    )
    sub("P.a[0] = G.a[1] = D.a[2]", "D.a[0] = G.a[1] = P.a[2]")
    sub("P.a[1] = sh.a;", "D.a[1] = sh.a;")
    sub("P.a[2] = sh.b;", "D.a[2] = sh.b;")
    splice(
        "  T iG = R.pow(mG)",
        "  for (int i = 0;",
        """  T iG = R.pow(mG), H = R.pow(R.scale(Q,.5),.5);
  T L = mul(bv,mul(iG,iG)), aa=mul(H,mul(F,iG)), NN=mul(aa,L);
  T WW=R.plus(mul(mul(H,bf),mul(iG,iG)),NN);
  JT state = {mul(R.scale(Qx,.25), R.pow(H)), mG, aa, L, WW, NN};
""",
    )
    splice(
        "    I P = sh.eval(a)",
        "      ++cut;",
        """    I D = sh.eval(a), G = a.L, P = a.J, L = a.L, J = a.J;
    I K = 2 * G * P * D;
    if (((sh.a||sh.b) && (D.hi()<sh.before.lo() || D.lo()>sh.before.hi())) ||
        D.hi()<originalD.lo() || D.lo()>originalD.hi() || D.hi()<=0 ||
        (G*G*P).lo()>0x1p-23 || K.lo()>0x1p-13) {
""",
    )
    sub("I originalP;", "I originalD;")
    splice(
        "    if (t.lo()>0x1p-16",
        "      if (test(a, Pars(m, t), t))",
        """    if (t.lo()>0x1p-20 || (P*D*D-2*A*A).lo()>0) {
      ++cut;
      return true;
    }
    if (D.lo()>0) {
""",
    )
    sub("++restarts > 150000", "++restarts > 100000")
    sub("sh = {P,alpha,beta,L.x,J.x};", "sh = {D,alpha,beta,L.x,J.x};")
    sub("while (a.G.r < P.r + w)", "while (a.G.r < D.r + w)")
    splice(
        "    double x = a.G.r*",
        "    I &v = prefer",
        "    double x = a.G.r, y = L.r * 8, z = J.r * 8;\n",
    )
    splice(
        "  if (n<0 || n>=2048",
        "    return 1;",
        """  if (n<3 || n>15 || i<0 || i>22 || j<0 || j>31)
    return 2;
  Test u;
  u.originalD=I((n+.5)/8,1./16);
  I g=i<8 ? I((i+.5)/1024,1./2048) : I((i-7+.5)/128,1./256);
  I p=i<8 ? I((j+.5)/1024,1./2048) : i<15 ? I(0x1p-10,0x1p-10) : I(0x1p-16,0x1p-16);
  if (!u.cover({u.originalD,g,p}))
""",
    )
    return s


def tiles():
    return (
        [key for key in product(range(8, 13), range(8), range(32)) if key[1:] != (0, 0)]
        + list(product(range(8, 13), range(8, 15), [0]))
        + list(product(range(3, 16), range(15, 23), [0]))
    )


def check():
    m = Q(639, 1280)
    assert Q(511, 1024) < m and 2 * m**3 * (1 - m) > Q(124, 1000)
    assert Q(1, 2**23) < Q(1, 128) ** 3
    assert Q(1, 8) ** 2 * (Q(1, 8) + Q(256, 127)) < Q(124, 1000)
    assert Q(1, 2**23) * 16**2 == Q(1, 2**15)
    assert Q(1, 2**23) * 128**2 == Q(1, 2**9)
    assert Q(8, 16) - Q(1, 2**15) > Q(3, 8)
    assert Q(16, 8) == 2
    assert len(set(tiles())) == 1275 + 35 + 104
    print(
        "PASS rational bounds, closed grids and source",
        sha256(source().encode()).hexdigest(),
    )


def audit(lines):
    trijet.audit(lines, tiles())
    rows = [list(map(int, line.split()[1:])) for line in lines]
    for row in rows:
        n, i, j, cells, germs, steps, good, drops, cuts, depth = row
        assert 0 <= depth <= 55 and cells <= 200001
        assert good + drops <= steps <= 501 * germs
    for name, lo, hi in [("small", 0, 8), ("middle", 8, 15), ("upper", 15, 23)]:
        part = [r[3:] for r in rows if lo <= r[1] < hi]
        print(
            name,
            len(part),
            *[sum(x) for x in list(zip(*part))[:-1]],
            max(r[-1] for r in part),
        )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    group = parser.add_mutually_exclusive_group()
    for opt in ("audit", "sample", "record", "source"):
        group.add_argument("--" + opt, type=Path)
    args = parser.parse_args()
    check()
    if args.source:
        args.source.mkdir()
        (args.source / "g_panel.cpp").write_text(source())
        return
    keys = tiles()
    if args.audit or args.sample:
        lines = (args.audit or args.sample).read_text().splitlines()
        audit(lines)
        if args.audit:
            return
        saved = {tuple(map(int, line.split()[1:4])): line for line in lines}
        keys = [(11, 6, 2), (10, 8, 0), (9, 18, 0)]
    with TemporaryDirectory(prefix="pc3461-panel-") as tmp:
        f = Path(tmp) / "g_panel.cpp"
        f.write_text(source())
        binary = f.with_suffix("")
        compile_cpp(f, binary)

        def one(key):
            run1 = run([binary, *map(str, key)], capture_output=True, text=True)
            if run1.returncode or run1.stdout.split()[:4] != ["PASS", *map(str, key)]:
                raise RuntimeError((key, run1.stdout, run1.stderr))
            return run1.stdout.strip()

        order = sorted(keys, key=lambda k: (k != (12, 1, 0), k[2], k[1], -k[0]))
        with ThreadPoolExecutor(args.jobs) as pool:
            answers = dict(zip(order, pool.map(one, order)))
        if args.sample:
            for k in keys:
                assert saved[k] == answers[k]
                print("PASS sample", answers[k])
            return
        lines = [answers[k] for k in keys]
        audit(lines)
        if args.record:
            with args.record.open("x") as out:
                out.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
