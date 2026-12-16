"""Varying-K stable half-line derivatives. Run from the PC-3461 root."""

from hashlib import sha256
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(BASE))
import uniform_flow
from middle_flow import compile_cpp

# r, s*, C, D*, k, lambda_* (in hundredths).
ROWS = [
    (80, 10, 80, 150, 280, 100),
    (87, 12, 80, 100, 280, 100),
    (87, 15, 65, 75, 280, 50),
    (87, 19, 45, 50, 280, 25),
    (65, 10, 60, 90, 400, 50),
    (80, 7, 135, 200, 280, 160),
    (60, 6, 120, 150, 400, 120),
]


def subst(s, a, b):
    if s.count(a) != 1:
        raise ValueError(a)
    return s.replace(a, b)


def cones():
    s = (BASE / "mid_cone.cpp").read_text()
    if (
        sha256(s.encode()).hexdigest()
        != "ee4dfe86644cd6c3e0488fdd5c0ba5a77387760e785d81d51615e7d7f0bfc2fe"
    ):
        raise RuntimeError("mid_cone.cpp changed")
    s = subst(s, "bool tapered=false;", "bool tapered=false; I limit;")
    s = subst(
        s,
        "for(int i:{-1,1}) {",
        """I arg=k.z*(k.f[2]*s*x-k.c[2]*mu*sq(s));
        I forcing=limit*(1+arg*Remainder(arg).one);
        for(int i:{-1,1}) {""",
    )
    s = subst(s, "Xo=(R+p*Y)", "Xo=(R+p*Y-.5*forcing)")
    s = subst(s, "-i*e.A*Xo;", "-i*(e.A*Xo+.5*k.z*k.c[2]*forcing);")
    s = subst(s, "Y*Z+e.B*Xo)", "Y*Z+e.B*Xo+d*k.f[2]*forcing/6)")
    s = s[: s.index("    for(Block t:")]
    for r, h, C, D, k, limit in ROWS:
        for lam in [0, limit]:
            s += f"    Tester{{Block({r},{h},{C},{D},{k}),false,q({lam})}}.run();\n"
    return s + "}\n#endif\n"


def flow():
    s = uniform_flow.source()
    if (
        sha256(s.encode()).hexdigest()
        != "f28d35374f773def81648c2067bca37e1d166daa3b16928d2b3c7b155ea8d9e1"
    ):
        raise RuntimeError("uniform_flow.source() changed")
    s = subst(s, "I slope;", "I slope, vt, vm;")
    s = subst(
        s, "slope * a[0][i] + a[1][i]", "slope * a[0][i] + vt * a[1][i] - vm * a[2][i]"
    )
    s = subst(
        s,
        "abs(a[0]) * u.w[0] + abs(a[1])",
        "abs(a[0])*u.w[0] + abs(a[1])*u.w[1] + abs(a[2])*u.w[2]",
    )
    s = subst(
        s, "abs(a) * u.w[0] + abs(b)", "abs(a)*u.w[0] + abs(b)*u.w[1] + abs(c)*u.w[2]"
    )
    s = (
        s[: s.index("  I V=-logarithm(t)")]
        + """  I g0=m*X*root(t), P=2*m*(1-m)/sq(X);
  I K=8*m*m*m*sq(1-m)*(1-2*m), Kd=8*sq(m)*(1-m)*(3*m-1)*(3-4*m);
  I den=K+4*g0*sq(P)*(1-g0);
  u.vm=den.lo()>0 ? I(1) : den;
  I dlogP=den.lo()>0 ? Kd/den : Kd;
  u.slope=.5*X*(u.vm*(1/(1-m)-1/m)-dlogP);
  u.vt=t*(dlogP+u.vm*(3/m-1/(1-m)));
  u.w={u.slope.mag(), u.vt.mag(), u.vm.mag()};
"""
        + s[s.index("  if (u.w[0] >") :]
    )
    s = (
        s[: s.index("    I dU = c.m.hi()")]
        + """    I dU=3*Gt/G+dl/l;
"""
        + s[s.index("    I de = -(dl / l") :]
    )
    rows = ",\n".join(
        "      {%d,%d,%d,%d,%d}" % (r, h, C, D, limit) for r, h, C, D, k, limit in ROWS
    )
    s = (
        s[: s.index("    double v = lowerAbs(dP);")]
        + """    double v=dP.lo();
    if (v<1.e-48 || v>1.e48) return false;
    double de2 = energy(de / c.z, dZ).hi();
    I m=c.m;
    I lambda=2*u.vm*(3-4*m)/(m*(1-m)*c.z);
    constexpr int rows[][5]={
"""
        + rows
        + """
    };
    for (auto &row:rows) {
      auto [r0,s0,C,D,limit]=row;
      if (R.lo()>r0*.01+1.e-7 && e2<s0*s0*.0001-1.e-7 &&
          dR.mag()<(D*.01-1.e-7)*v && de2<(C*C*.0001-1.e-7)*v*v &&
          lambda.hi()<(limit*.01-1.e-7)*v) return true;
    }
    return false;
"""
        + s[s.index("  } catch (Bad &) {", s.index("    double v = lowerAbs(dP);")) :]
    )
    pressure = (BASE / "volume_cut.cpp").read_text()
    if (
        sha256(pressure.encode()).hexdigest()
        != "517f4fbec2eb3efbe01cfbb186a11b34c074be1fac382a7861e2b86fc4a0ca03"
    ):
        raise RuntimeError("volume_cut.cpp changed")
    early = (
        Path(__file__)
        .with_suffix(".cpp")
        .read_text()
        .replace("bool incoming(", pressure.split("bool cone")[0] + "bool incoming(")
    )
    s = s[: s.index("bool slowCut(")] + early + s[s.index("struct Test {") :]
    s = subst(s, "slowCut(u, c, outer)", "incoming(u, c)")
    s = (
        s[: s.index("    I X = a.X, t = a.t, m = a.m, z")]
        + """    I X=a.X,t=a.t,m=a.m;
    I g=m*X*root(t), l=(2-2*m)/(X*X*X*root(t)), j=(2-4*m)*X*X*X/root(t);
    if ((2*m*(1-m)/sq(X)).lo()>2.75 || g.lo()>=1 || (g/2+3*(2*m*(1-m))/(16*X*X)).lo()>1 ||
        (6*g+l+j).hi()<4) {
      ++cut;
      return true;
    }
"""
        + s[s.index("    if (test(a, Pars(m, t), 1))") :]
    )
    s = (
        s[: s.index("    double scale = .55")]
        + """    double scale = .55 + .18 / std::max(.025, abs(X.x - 1));
    double peak = max(X.r, m.r * std::min(5., 1.1 + abs(X.x - 1)));
"""
        + s[s.index("    I &v = t.r * scale") :]
    )
    s = (
        s[: s.index("  if (argc != 4)")]
        + """  if (argc!=5) return 2;
  int n=atoi(argv[1]), j=atoi(argv[2]), first=atoi(argv[3]), last=atoi(argv[4]);
  if(n<86 || n>=128 || j<1 || j>=32 || first<4 || last>272 || first>=last) return 2;
  I m((n+.5)/256,1./512), t((j+.5)/32,1./64);
  Test sol;
  sol.outer=true;
  sol.last=(n==127);
  for(int i=first;i<last;i++) {
    sol.restarts=0;
    if(!sol.cover({I((i+.5)/16,1./32),t,m})) {
      sol.report(); return 1;
    }
  }
  sol.report();
}
"""
    )
    return s


def build(directory):
    for name, src in [("cone", cones()), ("flow", flow())]:
        path = Path(directory) / (name + ".cpp")
        path.write_text(src)
        compile_cpp(path, path.with_suffix(""))


def verify_forcing():
    # Bounds in halfline_interval.md §1. Read the exact rational row data.
    from fractions import Fraction as Q
    from math import isqrt

    code = Path(__file__).with_suffix(".cpp").read_text()
    data = code.split("constexpr double rows[][13]={")[1].split("};")[0]
    rows = [line.strip().strip(",{}") for line in data.strip().splitlines()]
    if len(rows) != 11:
        raise ValueError("Unexpected number of incoming cones")
    for row in rows:
        _, d, M, _, E, R, low, g, _, C, A, b, alpha = map(
            Q, row.replace("./", "/").split(",")
        )
        root = Q(isqrt(int(M * 10**12)) + 1, 10**6)
        z = d * d
        c = Q(71, 100)
        w = 1 - z * Q(6, 5) * E - Q(3, 4) * z * z * c * E * E
        radial = (A - b * root - alpha * (1 + R)) * w - M * (1 + g * z) * z * c
        angle = C * w - 2 * root * d * (Q(2, 5) + z * c * E / 4)
        if not (
            low <= g
            and Q(3, 4) * z * E * E < M
            and w > Q(67, 100)
            and radial > Q(7, 100)
            and angle > Q(23, 100)
        ):
            raise ArithmeticError(row)
    print("PASS 11 inward forcing checks")


def tiles():
    # Lower endpoint in units 1/32 for each n.
    low = [
        26,
        24,
        22,
        20,
        18,
        18,
        16,
        16,
        14,
        13,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        12,
        13,
        13,
        13,
        13,
        14,
        14,
        14,
        14,
        14,
        14,
        13,
        14,
        14,
        13,
    ]
    return [(n, j) for n in range(88, 128) for j in range(low[n - 88], 32)]


def parse(line):
    x = line.split()
    names = "cells depth failed good exclusions cut germs steps".split()
    if x[::2] != names or len(x) != 16:
        raise ValueError(line)
    return tuple(map(int, x[1::2]))


def audit(lines):
    keys = set(tiles())
    totals = [0] * 8
    for line in lines:
        n, j, *stats = map(int, line.split())
        keys.remove((n, j))
        cells, depth, failed, good, excluded, cut, germs, steps = stats
        if (
            min(stats) < 0
            or failed
            or depth > 61
            or cells != 2 * (good + excluded + cut) - 268
            or germs + cut > cells
            or steps < good + excluded
        ):
            raise ValueError(line)
        for i, t in enumerate(stats):
            totals[i] = max(totals[i], t) if i == 1 else totals[i] + t
    if keys:
        raise ValueError(f"Missing tiles {sorted(keys)}")
    print("PASS", len(lines), "tiles")
    print("cells max-depth failed good exclusions cut germs steps")
    print(*totals)
    for name, src in [("cone", cones()), ("flow", flow())]:
        print(name, sha256(src.encode()).hexdigest())


def main():
    from argparse import ArgumentParser
    from concurrent.futures import ThreadPoolExecutor
    from subprocess import run
    from tempfile import TemporaryDirectory

    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--build", type=Path)
    group.add_argument("--audit", type=Path)
    group.add_argument("--record", type=Path)
    group.add_argument("--sample", type=Path)
    args = p.parse_args()
    verify_forcing()
    if args.build:
        args.build.mkdir(exist_ok=True)
        build(args.build)
        return
    if args.audit:
        print("Saved counts only")
        audit(args.audit.read_text().splitlines())
        return
    with TemporaryDirectory(prefix="pc3461-halfline-") as d:
        build(d)
        run([Path(d) / "cone"], check=True)

        def one(tile):
            n, j = tile
            result = run(
                [Path(d) / "flow", str(n), str(j), "4", "272"],
                text=True,
                capture_output=True,
            )
            if result.returncode:
                raise RuntimeError((tile, result.stdout, result.stderr))
            return " ".join(map(str, (n, j, *parse(result.stdout))))

        if args.sample:
            saved = args.sample.read_text().splitlines()
            audit(saved)
            for tile in [(88, 30), (97, 27), (113, 19), (127, 25)]:
                result = one(tile)
                if result not in saved:
                    raise ValueError(result)
                print("PASS sampled", result)
            return
        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(one, tiles()))
        audit(lines)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
