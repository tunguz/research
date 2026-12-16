"""Fixed-curvature derivative at all three vertices. Run from the PC-3461 root."""

import sys
from hashlib import sha256
from pathlib import Path

BASE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(BASE))
import vertex_flow
import g_vertex
from middle_flow import compile_cpp


def sub(s, old, new):
    if s.count(old) != 1:
        raise ValueError(old)
    return s.replace(old, new)


def section(s, lo, hi, t):
    i = s.index(lo)
    return s[:i] + t + s[s.index(hi, i) :]


def exit_source():
    s = vertex_flow.source(True)
    assert (
        sha256(s.encode()).hexdigest()
        == "efb1ef7fabb479da061b4d6a1e7e6eb63fe85cd7dcff4c7533b940868ef12a5b"
    )
    s = sub(s, "vdw=1./16,vdh=2.,vdj=1./512", "vdw=.5,vdh=0.,vdj=.015625")
    s = sub(s, "b.s={0.,vdw,vdw,vdh*vl,vdj};", "b.s={0.,vdw,1.5,vdh*vl,vdj};")
    s = sub(s, "vj=1./2048", "vj=0x1p-29")
    s = sub(s, "I(.5-1./2048,1./2048)", "I(.5-0x1p-36,0x1p-36)")
    s = section(
        s, "    I dU = c.m.hi()", "    I de = -(dl / l", "    I dU=3*Gt/G+dl/l;\n"
    )
    s = section(
        s,
        "    double v = lowerAbs(dP);",
        "  } catch (Bad &) {",
        """    double v=dP.lo();
    if (v<1.e-48 || v>1.e48) return false;
    double de2 = energy(de / c.z, dZ).hi();
    I lambda=I(0x1p-16)/(c.m*c.m*c.m*sq(c.L0)*sq(c.z));
    if(R.lo()>.870001 && e2<.022499 &&
       dR.mag()<.749999*v && de2<.422499*v*v && lambda.hi()<.499999*v) return true;
    if(R.lo()>.870001 && e2<.036099 &&
       dR.mag()<.499999*v && de2<.202499*v*v && lambda.hi()<.249999*v) return true;
    return R.lo()>.800001 && e2<.009999 &&
           dR.mag()<1.499999*v && de2<.639999*v*v && lambda.hi()<.999999*v;
""",
    )
    s = sub(s, "cells>30000", "cells>80000")
    s = sub(
        s,
        "Box block(I a,I v,I w,I l,I j) {",
        "int corner;\nBox block(I a,I v,I w,I l,I j) {",
    )
    s = sub(
        s,
        "ed[i]=wide(U[i].r+vdw*V0[i].r);",
        """I extra=V0[i]*(corner&1?.25:-.25)+W[i]*((corner>>1)*.75-1.125);
    b.a[1][i]=extra.x;
    ed[i]=wide(U[i].r+extra.r+.25*V0[i].r);""",
    )
    s = sub(s, "b.s={0.,vdw,1.5,vdh*vl,vdj};", "b.s={0.,vdw/2,.375,vdh*vl,vdj};")
    return sub(
        s, "if(task < -1 || task>=16)", "corner=task;task=2;if(corner<0||corner>=8)"
    )


def raw_solver():
    """Independent chart for the first variation. No scaled adjoint."""
    s = vertex_flow.source(False)
    assert (
        sha256(s.encode()).hexdigest()
        == "70e591de67aef1902c258b9df0ae8bd4277690a6f03f07959cde05f0d196e7dc"
    )
    s = s[s.index("using V =") : s.index("void clip(")]
    s = section(
        s,
        "int which,expon;",
        "  u.h={major.r",
        """// Here major, lam, rad are the raw g, P, D intervals.
Box seed(I major, I lam, I rad,int N,double x) {
  Box u{};
  u.slope=0.; u.dlambda=1.; u.drad=2*(1-major);
""",
    )
    s = section(
        s,
        "  T one=R.point(1),M=",
        "  T g[36]",
        """  T one=R.point(1),G=input(major,0),P=input(lam,1),D=input(rad,2);
""",
    )
    s = section(
        s,
        "  T gp = mul(q0,P)",
        "  bt[0] =",
        """  T gp=mul(G,P),gd=mul(G,D),pd=mul(P,D),bt[36]{};
""",
    )
    s = section(
        s,
        "  T iG = R.pow(mG)",
        "  for (int i = 0; i < 6; i++) {",
        """  T iG=R.pow(mG), C=R.pow(R.scale(Q,.5),.5), iG2=mul(iG,iG);
  T L=mul(bv,iG2), a=mul(C,mul(F,iG)), B=mul(a,L);
  T f=R.plus(B,mul(C,mul(bf,iG2)));
  JT state={mul(R.scale(Qx,.25),R.pow(C)),mG,a,L,f,B};
""",
    )
    # R,G,a,L,F=Lp,B=La. All products, including the two B terms,
    # use the same component list for the series and its two absolute tails.
    s = sub(s, "R, G, a, L, p, J.", "R, G, a, L, F, B.")
    products = [
        (0, -1, 0, 0),
        (1, 1, 1, 2),
        (2, -1, 0, 2),
        (4, 1, 0, 4),
        (4, -3, 2, 5),
        (5, 1, 2, 4),
        (5, -3, 2, 5),
        (5, 1, 3, 1),
        (5, 0.5, 3, 3),
        (5, -1, 0, 5),
    ]
    linear = [(0, 1.5, 1), (2, 1, 1), (2, 0.5, 3), (3, 1, 4), (3, -3, 5), (5, -1, 3)]
    tail = "  void bilinear(double,const Abs &x,const Abs &y){\n"
    terms = f"    Acc x[{len(products)}]{{}},v[6]{{}};\n    for(int j=0;j<=n;j++) {{\n"
    rhs = "    if(n==0){v[0].add(-.5);v[2].add(-1.);}\n"
    for k, (i, c, j, l) in enumerate(products):
        tail += f"    term({i},{abs(c)},x,{j},y,{l});\n"
        terms += f"      x[{k}].prod(a[j][{j}],a[n-j][{l}]);\n"
        rhs += f"    v[{i}].add({c},x[{k}]);\n"
    tail += "  }\n  void linear(double,const Abs &x){\n"
    for i, c, j in linear:
        tail += f"    a[{i}]+={abs(c)}*x.a[{j}]; b[{i}]+={abs(c)}*x.b[{j}];\n"
        rhs += f"    v[{i}].add({c},a[n][{j}]);\n"
    s = section(s, "  void bilinear(", "};\nconstexpr int deg", tail + "  }\n")
    s = section(
        s, "    Acc x[11]", "    for(int i=0;i<6;i++)a[n+1]", terms + "    }\n" + rhs
    )
    s = section(
        s, "  // Bound the variation", "  return out;", "  out.hint=out.rel=0;\n"
    )
    s = section(s, "  I d=1-I(e.hint)", "  u.c = e.c;", "")
    return "namespace raw {\n" + s + "}\n"


def incoming(third=False):
    s = g_vertex.vertex(True) if third else vertex_flow.source(False)
    s = section(
        s,
        "  u.slope=-major;",
        "  u.h={major.r",
        "  (void)rmax; u.slope=u.dlambda=u.drad=I(0.);\n",
    )
    s = sub(
        s,
        "bool testA(const Box &b){",
        raw_solver()
        + """
bool testA(const Box &b, const raw::Box &v){""",
    )
    s = section(
        s,
        "  double d=max(der[0]",
        "}\nbool cover(",
        """  auto t0=v.tangent();
  auto copy=[](raw::I a){return I(a.x,a.r);};
  I x=copy(t0[0]),g=copy(t0[1]),z=copy(t0[2]),l=copy(t0[3]),f0=copy(t0[4]);
  I nu=(s-1)/2, psi=f0-y[4]*l;
  I xi=(z-l/2+(1+nu)*(g-l/2))/s, eta=(nu*(g-l/2)-(z-l/2))/s;
  double d=l.lo();
  return d>=1 && xi.mag()<=d/2 && eta.mag()<=d/16 &&
         (x-l/4).mag()<=d*.34375 && psi.mag()<=d*.01953125;
""",
    )
    s = sub(
        s,
        "    for(;k<215;k++){",
        """    auto copy=[](I a){return raw::I(a.x,a.r);};
    I g=which==2?M:lam*rad,P=which==1?M:which==2?lam*rad:(1-lam)*rad;
    I D=which==0?M:(1-lam)*rad;
    auto q=raw::seed(copy(g),copy(P),copy(D),which==2?28:26,which==2?.1875:which?.3125:.5);
    for(;k<215;k++){""",
    )
    s = sub(s, "if(testA(b))", "if(testA(b,q))")
    s = sub(
        s,
        "b=advance(b,v>8?.015625:v>3?.03125:v>1.5?.0625:.125);",
        """double h=v>8?.015625:v>3?.03125:v>1.5?.0625:.125;
      b=advance(b,h);q=raw::advance(q,h);""",
    )
    s = sub(
        s,
        "catch(Drop&){++excluded;return true;}catch(Bad&){}",
        "catch(Drop&){++excluded;return true;}catch(Bad&){}catch(raw::Bad&){}",
    )
    s = s.replace("expon!=30", "expon!=24")
    return s


def keys(part):
    if part != "exit":
        for first in [
            1584,
            2604,
            1023,
            *range(1578, 1584),
            1585,
            *range(2598, 2604),
            2605,
        ]:
            k = 2 if first == 1023 else int(first >= 2598)
            for i in range(16):
                yield (int(k == 2), k, 24, first, i)
    if part != "entry":
        for i in range(8):
            yield (2, i)


def main():
    from argparse import ArgumentParser
    from concurrent.futures import ThreadPoolExecutor
    from tempfile import TemporaryDirectory
    from subprocess import run
    import collections

    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--part", choices=["entry", "exit", "all"], default="all")
    p.add_argument("--source", type=Path)
    opt = p.parse_args()
    if not __debug__:
        raise ValueError("Enable assertions")
    data = [incoming(), incoming(True), exit_source()]
    work = list(keys(opt.part))
    with TemporaryDirectory() as tmp:
        bins = {}
        if opt.source:
            opt.source.mkdir(exist_ok=True)
        for case in sorted(set(k[0] for k in work)):
            src = (opt.source or Path(tmp)) / f"half_vertex_{case}.cpp"
            src.write_text(data[case])
            print("source", case, sha256(data[case].encode()).hexdigest(), flush=True)
            if opt.source:
                continue
            bins[case] = src.with_suffix("")
            compile_cpp(src, bins[case])
        if opt.source:
            return

        def one(key):
            proc = run(
                [bins[key[0]], *map(str, key[1:])], capture_output=True, text=True
            )
            if proc.returncode:
                print("FAILED", key, proc.stdout, proc.stderr, flush=True)
                return None
            words = proc.stdout.split()
            assert (
                words[::2] == ["cells", "good", "excluded", "steps", "depth"]
                and len(words) == 10
            )
            result = list(map(int, words[1::2]))
            assert min(result) >= 0 and result[0] == 2 * sum(result[1:3]) - 1
            return result

        with ThreadPoolExecutor(opt.jobs) as t:
            counts = collections.defaultdict(lambda: [0] * 6)
            failed = []
            for key, row in zip(work, t.map(one, work)):
                if row is None:
                    failed.append(key)
                    continue
                k = key[1] if key[0] < 2 else 3
                a = counts[k]
                a[0] += 1
                for j in range(4):
                    a[j + 1] += row[j]
                a[5] = max(a[5], row[-1])
                if a[0] % 16 == 0:
                    print("checked", k, a, flush=True)
        assert not failed, failed
        for k in sorted(counts):
            print("PASS", ("D", "P", "g", "exit")[k], counts[k])


if __name__ == "__main__":
    main()
