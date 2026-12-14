"""Certify the remaining positive directions. See PLUS_FLOW.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import axis_zero_g
import negative_jets
import verify_jet_separation
from middle_flow import compile_cpp
from fifteen_small_x import exp_bounds


def bounds():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = Q(13, 8)
    b = Q(1, 65536)
    assert b / p < Q(1, 300) ** 2
    assert b < Q(1, 40) ** 3
    assert Q(3, 8192) < Q(".000367")
    assert Q(27, 64) == Q(".421875")
    assert Q(27, 64) * Q(1, 2**24) > Q(1, 2**26)
    assert Q(1, 16) + Q(27, 64 * 300) < Q(1, 8)
    assert 64 < 27 * 3
    assert (2 - Q(1, 3)) / (3 + Q(1, 39)) > Q(1, 2) + Q(1, 70)
    assert (2 - Q(4, 5)) / (3 + Q(1, 39)) + Q(1, 6) > Q(1, 2) + Q(1, 70)
    assert p**3 * 8 / (1 + Q(4 * 20, 39)) ** 2 > 1
    assert p**3 * 8 / (1 + Q(10, 39)) ** 2 > exp_bounds(Q(3))[1]
    assert exp_bounds(Q(7, 10))[0] > 2
    assert Q(2, 3) + Q(1, 4) < 1
    assert Q(1, 2) + Q(1, 70) == Q(1, 2) * (1 + Q(1, 35))
    print("PASS radial cover and normalization inequalities")


def scalar():
    if (
        sha256(verify_jet_separation.source().encode()).hexdigest()
        != "3535dd4d1721d84f7e4981487d8aadb2931c662c7359e368b9762212c9d1224c"
    ):
        raise ValueError("Changed scalar solver")
    verify_jet_separation.replay(verify_jet_separation.source(), [(2, 0, 208, 1, 0)])


# Both variants use r=D+27g/64. The variables below are increments of
# g and r, after multiplying the fixed-direction variation by alpha.
FINE = """
  (void)t;
  I dg=I(9.,9.)*G0, dr=I(-8.5,8.5)*D0+.421875*dg;"""
BROAD = """
  auto bounds=[](double l,double h) {
    if(l>h) throw Drop{};
    return I(l)+I(.5,.5)*(I(h)-l);
  };
  I g1=max(0.,G0.lo()), g2=G0.hi(), d1=max(0.,D0.lo()), d2=D0.hi();
  I A1=2*g1*39/40, A2=2*g2;
  double t1=(A1/(d2+A1)).lo(),t2=(A2/(d1+A2)).hi();
  I chi=bounds(((2-I(t2))/(3+I(1)/39)).lo(), ((2-I(t1))/3).hi());
  double c1=0,c2=.25;
  if(t.lo()>0){
    I value=logarithm(I(P0.lo())/(g2+(20*d2)/39))/(-3*logarithm(I(t.lo())));
    c1=max(c1,value.lo());
  }
  if((g1+d1).lo()>0 && t.hi()<1) {
    I value=logarithm(I(P0.hi())/(g1+d1/2))/(-3*logarithm(I(t.hi())));
    c2=min(c2,value.hi());
  }
  I sig=chi+bounds(c1,c2);
  I alpha=bounds(max(1.,(1/(2*I(sig.hi())-1)).lo()), sig.lo()>.5?min(35.,(1/(2*I(sig.lo())-1)).hi()):35.);
  I dg=(1+alpha)*G0/2, dr=((1-alpha)*D0)/2+.421875*dg;"""


def source(fine):
    p = axis_zero_g.refined()
    n = negative_jets.outer()
    if (
        sha256(p.encode()).hexdigest()
        != "7021943059109a9ea4dfb6c67cb74d14d69662b3662b7c104e1fee1cd49b9d8f"
        or sha256(n.encode()).hexdigest()
        != "97a52d7b708b522034da0d0024a66e6218fe86a4650e8cf152abd5cca3093a9a"
    ):
        raise ValueError("Review adjusted parent solver")

    # Use the 6D engine with its own time steps, terminal cone and
    # necessary conditions. Replace only the data at the first cut and
    # the jet cover. Enclose W and N directly from the adjoint series.
    s = (
        n[: n.index("struct Shear {")]
        + p[p.index("struct Shear {") : p.index("  auto bisect = [&](bool lower) {")]
        + (FINE if fine else BROAD)
        + """
  Box u{};
  u.slope={-P0-sh.a*dg-sh.b*dr, dg, dr};
  if (u.slope[0].hi() < -0x1p-10) {
    u.slope = {1., u.slope[1]/u.slope[0], u.slope[2]/u.slope[0]};
  }
"""
        + p[p.index("  u.w = {u.slope[0]") : p.index("  T iG = R.pow(mG)")]
        + """
  T iG=R.pow(mG), H=R.pow(R.scale(Q,.5),.5);
  T a0=mul(F,iG), L=mul(bv,mul(iG,iG)), aa=mul(H,a0);
  T N0=mul(aa,L), W0=R.plus(N0,mul(H,mul(bf,mul(iG,iG))));
  JT state={mul(R.scale(Qx,.25), R.pow(H)), mG, aa, L, W0, N0};
  for(int i=0;i<6;i++){
  """
        + p[p.index("  auto &out = state[i];") : p.index("// Only the homogeneous")]
        + n[n.index("// Only the homogeneous") : n.index("struct Test {")]
        + p[
            p.index("struct Test {") : p.index("  double step(const Box &u) {")
        ].replace("i < 5;", "i < 6;")
        + n[n.index("  double step(const Box &u) {") : n.index("  bool solve(Box")]
        + p[p.index("  bool solve(Box") : p.index("  double d=1./1024;")]
        + """  double d=std::ldexp(1.,-j);
  I big(1.5*d,.5*d);
  if (!u.cover({u.originalP,I((2*i+1)*d,d),big}))
"""
        + p[p.index('    return 1;\n  printf("PASS') :]
    )

    def sub(before, after):
        nonlocal s
        if s.count(before) != 1:
            raise ValueError(before)
        s = s.replace(before, after)

    sub("sheared g, L and E", "sheared P, g and r")
    sub("g and D.", "g and r.")
    sub("four parameter columns", "parameter columns")
    sub("D0 = in.J;", "D0 = in.J - .421875*G0;")
    sub(
        "P.a[1] = sh.a;",
        "D.a[1] = -.421875; D.r=(I(in.J.x)-.421875*I(G0.x)).r; P.a[1] = sh.a;",
    )
    sub(
        "if (l.lo() <= 0)",
        "if ((r+a/2).hi()<0 && (2*sq(r+a/2)-g).lo()>0) throw Drop{};\n  if (l.lo() <= 0)",
    )
    sub("beforeTurn(u,c) || ", "")
    sub("start(j, t, 24, .3125, sh)", "start(j, t, 28, .21875, sh)")
    sub("D = a.J,", "D = a.J-.421875*a.L,")
    extra = "" if fine else "G.lo()>1./300 + 0x1p-50 || D.lo()>0.0625 || "
    sub(
        "G.hi() <= 0 || P.hi()<.22",
        "D.hi()<=0 || G.hi() <= 0 || (G+D).hi()<0x1p-24 || " + extra + "P.hi()<.22",
    )
    sub("K.lo()>.00146", "K.lo()>.000367")
    sub("P.lo() > .003 && D.lo() > 0", "P.lo() > .003")
    sub("++restarts > 1200000", "++restarts > " + ("45000" if fine else "12000"))
    sub(
        "if (abs(u.a[0][i]) > 2 * abs(u.a[0][id]))",
        "if (abs(u.a[0][i]) > 2 * abs(u.a[0][id]) && i<3)",
    )
    sub(
        "dist > 2. && abs(alpha) < 100 && abs(beta) < 50 &&\n        a.G.r < .03125",
        "dist > 4. && a.G.r < .0078125 && abs(alpha)<1.e6 && abs(beta)<1.e6",
    )
    sub(
        "n<1 || n>21 || i<0 || i>15 || j<0 || j>=16",
        "n<13 || n>21 || i<0 || i>2 || " + ("j<12 || j>26" if fine else "j<4 || j>11"),
    )
    return s


def tiles():
    for n in range(13, 22):
        for j in range(4, 27):
            for i in range(3):
                if j < 12 and Q(n, 8) * Q(2 * i, 2**j) ** 2 > Q(1, 65536):
                    continue
                yield n, i, j


def audit(lines):
    expected = set(tiles())
    assert len(expected) == 504
    counts = [[], []]
    for row in lines:
        tag, *fields = row.split()
        a, i, j, *values = map(int, fields)
        if tag != "PASS" or (a, i, j) not in expected:
            raise ValueError(row)
        expected.remove((a, i, j))
        nodes, attempts, work, good, drop, cut, depth = values
        if (
            min(values) < 0
            or nodes != 2 * (good + drop + cut) - 1
            or not good + drop <= attempts <= nodes
            or not good + drop <= work <= 501 * attempts
            or depth > 55
        ):
            raise ValueError(row)
        counts[j >= 12].append(values)
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    for i, rows in enumerate(counts):
        print("Source", i, sha256(source(i).encode()).hexdigest())
        print(
            "PASS",
            ("broad", "fine")[i],
            len(rows),
            *[sum(col) for col in list(zip(*rows))[:-1]],
            max(r[-1] for r in rows),
        )
    print(
        "Total",
        len(lines),
        "tiles",
        sum(r[2] for rows in counts for r in rows),
        "trial steps",
    )


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--scalar", action="store_true")
    for flag in ("record", "audit", "source", "sample"):
        mode.add_argument("--" + flag, type=Path)
    opt = p.parse_args()
    bounds()
    if opt.scalar:
        scalar()
        return
    keys = list(tiles())
    if opt.audit or opt.sample:
        lines = (opt.audit or opt.sample).read_text().splitlines()
        audit(lines)
        if opt.audit:
            return
        saved = {tuple(map(int, row.split()[1:4])): row for row in lines}
        keys = [(19, 1, 10), (20, 0, 25)]
    with TemporaryDirectory(prefix="pc3461-plus-") as tmp:
        if opt.source:
            opt.source.mkdir()
        bins = []
        for i, name in enumerate(("broad", "fine")):
            f = (opt.source or Path(tmp)) / (name + ".cpp")
            f.write_text(source(i))
            bins.append(f.with_suffix(""))
            if not opt.source:
                compile_cpp(f, bins[i])
        if opt.source:
            return

        def one(key):
            cmd = [bins[key[2] >= 12], *map(str, key)]
            p = run(cmd, text=True, capture_output=True)
            if p.returncode or p.stdout.split()[:4] != ["PASS", *map(str, key)]:
                raise RuntimeError((key, p.stdout, p.stderr))
            return p.stdout.strip()

        order = sorted(keys, key=lambda k: (abs(k[0] - 19), k[2]))
        with ThreadPoolExecutor(opt.jobs) as pool:
            data = dict(zip(order, pool.map(one, order)))
        if opt.sample:
            for k in keys:
                if data[k] != saved[k]:
                    raise ValueError(k)
                print("PASS sample", data[k])
            return
        lines = [data[k] for k in keys]
        audit(lines)
        if opt.record:
            with opt.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
