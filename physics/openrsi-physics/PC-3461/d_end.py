"""Reproduce the D-dominant transversality calculation in D_END.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import axis_zero_g
import negative_jets
from middle_flow import compile_cpp


def source(large):
    """Adjoint axis expansion followed by regularized physical transport."""
    seed = axis_zero_g.source("long")
    flow = negative_jets.outer()
    pressure = Path(__file__).with_name("volume_w.cpp").read_text()
    for s0, digest in [
        (seed, "ec1f345ab417fde4378c6e1c4514647006a2234767308a2853996d6658aa2176"),
        (flow, "97a52d7b708b522034da0d0024a66e6218fe86a4650e8cf152abd5cca3093a9a"),
        (pressure, "2641852b7249cca9b250d6522fdb118a6809c69ecca0d3c987ed1cad751ed793"),
    ]:
        if sha256(s0.encode()).hexdigest() != digest:
            raise ValueError("Changed parent calculation")
    tail = "Box advance(Box u, double h);"
    cover = "struct Test {"
    inputs = "struct Input {"
    s = (
        flow[: flow.index(inputs)]
        + seed[seed.index(inputs) : seed.index(tail)].replace("< 5;", "< 6;")
        + flow[flow.index(tail) : flow.index(cover)]
        + seed[seed.index(cover) :].replace("< 5;", "< 6;")
    )

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    def splice(start, stop, text):
        nonlocal s
        a = s.index(start)
        b = s.index(stop, a)
        s = s[:a] + text + s[b:]

    sub(
        "// The independent variables are P (possibly sheared), g and D.",
        "// The independent variables are sheared D, r=P+g/8 and eta=g/8.",
    )
    splice(
        "  I P0 = sh.eval(in)",
        "  u.w = {u.slope",
        """  (void)t;
  I D0=sh.eval(in);
  Box u{};
  I deta=I(1.,1.)*in.J, dr=I(.5,1.5)*in.L;
  u.slope={-D0-sh.a*dr-sh.b*deta,dr,deta};
""",
    )
    splice(
        "  T one = R.point(1), P =",
        "  P.bounds(u);",
        """  T one = R.point(1), D = R.point(sh.center(in)), P = R.point(I(in.L.x)-in.J.x),
    G = R.point(8*in.J.x);
  D.a[0]=P.a[1]=1; P.a[2]=-1; G.a[2]=8;
  D.a[1]=sh.a;
  D.a[2]=sh.b;
""",
    )
    splice(
        "  T iG = R.pow(mG)",
        "  for (int i = 0;",
        """  T iG = R.pow(mG), H = R.pow(R.scale(Q,.5),.5);
  T L = mul(bv,mul(iG,iG)), aa=mul(H,mul(F,iG)), NN=mul(aa,L);
  T WW=R.plus(mul(mul(H,bf),mul(iG,iG)),NN);
  JT state = {mul(R.scale(Qx,.25), R.pow(H)), mG, aa, L, WW, NN};
""",
    )
    splice("bool cone(", "  auto [dr, Gt, da, dl, dw, dn]", pressure)
    step, solve = "  double step(const Box", "  bool solve(Box"
    splice(step, solve, flow[flow.index(step) : flow.index(solve)])
    sub("beforeTurn(u,c) || cone(u, c)", "cone(u, c)")
    sub("start(j, t, 20, .375, sh)", "start(j, t, 30, .5625, sh)")
    sub(
        "I P = sh.eval(a), G = a.L, D = a.J", "I D = sh.eval(a), G = 8*a.J, P = a.L-a.J"
    )
    s = s.replace("originalP", "originalD")
    cut = (
        "P.lo()>.046875 || G.lo()>0x1p-7"
        if large
        else "P.lo()>0x1p-10 || G.lo()>0x1p-10"
    )
    splice(
        "    if (((sh.a||sh.b)",
        "      ++cut;",
        """    if (((sh.a||sh.b) && (D.hi()<sh.before.lo() || D.lo()>sh.before.hi())) ||
        D.hi()<originalD.lo() || D.lo()>originalD.hi() || G.hi() <= 0 || P.hi()<=0 ||
        """
        + cut
        + """ || K.lo()>0x1p-13 || (G*G*P).lo()>0x1p-23) {
""",
    )
    sub("double l=.4970703125,r=.5;", "double l=.4990234375,r=.5;")
    sub("t.lo()>.0001220703125", "t.lo()>0x1p-20")
    sub(" || (9*P).hi()<2.", "")
    sub("if (P.lo() > .003 && D.lo() > 0)", "if (D.lo() > 0)")
    sub("lev > 54 || ++restarts > 1200000", "lev > 58 || ++restarts > 50000")
    sub("sh = {P,alpha", "sh = {D,alpha")
    sub("P.r + w", "D.r + w")
    sub("abs(alpha) < 100 && abs(beta) < 50", "abs(alpha) < 10000 && abs(beta) < 10000")
    sub(
        "double x = a.G.r, y = L.r * 8, z = J.r * 4;",
        "double x = a.G.r, y = L.r * 80, z = J.r * 64;",
    )
    lo, hi, exp = (5, 13, 11) if large else (10, 27, 14)
    splice(
        "  if (n<1 || n>21",
        "    return 1;",
        f"""  if (n<8 || n>=13 || i<{lo} || i>{hi} || j<0 || j>7)return 2;
  Test u;
  u.originalD=I((n+.5)/8,1./16);
  double d=std::ldexp(1.,-i);
  double h=min(d,0x1p-{exp}); I big(1.5*d,.5*d), small(h,h);
  if(j || ({int(large)} && n==12 && i>=12)) small=I((j+.5)*h/4,h/8);
  if (!u.cover({{u.originalD,big,small}}))
""",
    )
    return s


def tiles():
    for n in range(8, 13):
        for i in range(10, 28):
            yield (0, n, i, 0)
        for i in range(5, 14):
            for j in range(8 if n == 12 and i >= 12 else 1):
                yield (1, n, i, j)


def bounds():
    m = Q(511, 1024)
    assert 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) > Q(1, 8192)
    assert Q(1, 8) * Q(1, 2**20) == Q(1, 2**23) < Q(1, 128) ** 3
    assert Q(1, 128) ** 2 * (Q(1, 128) + Q(13, 8) * Q(64, 127)) < 2 * m**3 * (1 - m)
    assert Q(1, 1024) + Q(1, 8192) < Q(1, 512)
    assert Q(3, 64) + Q(1, 1024) < Q(1, 16)
    assert set(tiles()) == {
        (case, n, i, j)
        for case in range(2)
        for n in range(8, 13)
        for i in (range(5, 14) if case else range(10, 28))
        for j in range(8 if case == 1 and n == 12 and i in (12, 13) else 1)
    }
    print("PASS angular and jet bounds, panel ranges")


def audit(lines):
    need = set(tiles())
    totals = [[], []]
    for line in lines:
        z = tuple(map(int, line.split()))
        key = z[:-7]
        if key not in need:
            raise ValueError(line)
        need.remove(key)
        cells, germs, steps, good, drops, cuts, depth = z[-7:]
        if (
            min(z[-7:]) < 0
            or cells != 2 * (good + drops + cuts) - 1
            or cells != germs + cuts
            or steps < good
            or depth > 59
        ):
            raise ValueError(line)
        totals[key[0]].append(z[-7:])
    if need:
        raise ValueError(f"Missing {len(need)} tiles")
    for k, rows in enumerate(totals):
        print(
            "PASS",
            k,
            len(rows),
            *[sum(x) for x in list(zip(*rows))[:-1]],
            max(x[-1] for x in rows),
        )
        print("Source", k, sha256(source(k).encode()).hexdigest())
    print(
        "Total",
        len(lines),
        "tiles",
        sum(x[2] for rows in totals for x in rows),
        "trial steps",
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4)
    mode = p.add_mutually_exclusive_group()
    for part in ("audit", "sample", "record", "source"):
        mode.add_argument("--" + part, type=Path)
    args = p.parse_args()
    bounds()
    keys = list(tiles())
    if args.audit or args.sample:
        rows = (args.audit or args.sample).read_text().splitlines()
        audit(rows)
        if args.audit:
            return
        saved = {tuple(map(int, s.split()[:-7])): s for s in rows}
        keys = [(0, 12, 25, 0), (1, 11, 8, 0)]
    with TemporaryDirectory(prefix="d_end_") as temp:
        if args.source:
            args.source.mkdir()
        binaries = []
        for case in range(2):
            path = (args.source or Path(temp)) / f"d_end_{case}.cpp"
            path.write_text(source(case))
            exe = path.with_suffix("")
            binaries.append(exe)
            if not args.source:
                compile_cpp(path, exe)
        if args.source:
            return

        def replay(key):
            k, *cmd = key
            proc = run([binaries[k], *map(str, cmd)], text=True, capture_output=True)
            z = proc.stdout.split()
            if proc.returncode or z[:4] != ["PASS", *map(str, cmd)] or len(z) != 11:
                raise RuntimeError((key, proc.stdout, proc.stderr))
            return " ".join([str(k), *z[1:]])

        order = sorted(
            keys,
            key=lambda k: (
                k[0] != 1 or k[1] != 12 or k[2] < 12,
                k[1] not in (11, 12),
                -k[0],
                k[2],
            ),
        )
        with ThreadPoolExecutor(args.jobs) as pool:
            results = dict(zip(order, pool.map(replay, order)))
        if args.sample:
            for k in keys:
                if saved[k] != results[k]:
                    raise ValueError(k)
                print("PASS sample", saved[k])
            return
        rows = [results[k] for k in keys]
        audit(rows)
        if args.record:
            with args.record.open("x") as out:
                out.write("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
