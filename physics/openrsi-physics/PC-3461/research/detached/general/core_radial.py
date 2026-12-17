"""Large D in the compact contact test. See core_radial.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import interior_geometry as base
from contact_middle import check
from halfline_vertex import section, sub, compile_cpp


def pin(code, digest):
    if sha256(code.encode()).hexdigest() != digest:
        raise RuntimeError("Review the changed interval solver")
    return code


# Coefficients are exact dyadics. Comments record exploratory fit errors.
# Only the recomputed interval bound on pred() is used for coverage.
FIT = """{0.40289306640625,-0.9394378662109375,-0.707763671875,1.3983612060546875,1.6453704833984375,1.7581787109375},  // 0.019465955362776177
{0.5778656005859375,-0.7093963623046875,-1.7168426513671875,0.14178466796875,0.8790435791015625,5.0456085205078125},  // 0.011341521788494846
{0.800750732421875,-0.6827850341796875,-3.7061614990234375,-0.5460205078125,4.56231689453125,11.109085083007812},  // 0.008288227519533176
{1.013580322265625,-0.8865814208984375,-6.1009979248046875,-0.8726806640625,10.240127563476562,26.038162231445312},  // 0.004103960992011602
{1.1782379150390625,-1.0629730224609375,-8.968307495117188,-1.5446929931640625,18.843124389648438,80.894775390625},  // 0.001551222483597181
{1.29791259765625,-1.2406158447265625,-12.509658813476562,-2.506072998046875,31.668182373046875,223.26046752929688},  // 0.0004788071976495889
{1.3812103271484375,-1.421478271484375,-17.021560668945312,-3.59930419921875,51.118865966796875,607.2080078125},  // 0.0001689587436277673
{1.4377288818359375,-1.5858917236328125,-22.716400146484375,-4.787445068359375,77.04791259765625,1466.5834503173828},  // 3.431432723188799e-05
"""


def affine():
    s = pin(
        base.source(),
        "5f21041b917fbda7afa84952c7b8ef99d02df53b36830294709c2c303a3600db",
    )
    s = s.replace(
        "Y.hi() <= 0 || Y.lo()>4 || (g+Y).hi()<.0078125 || g.lo()>.5",
        "Y.hi() < 1./512 || Y.lo()>1.5 || (g+Y).hi()<.0078125 || (3*g).lo()>1 || g.hi() < 1./512 || (M+Y).hi()<.25",
    )
    s = s.replace(
        "  I kv = 2 * g * P * D;",
        """  I kv = 2 * g * P * D;
  if ((kv-P*P*(4*g-6*sq(g)-P)).hi()<0) {excluded++;return true;}""",
    )
    s = s.replace("double peak;", "double peak,cut;")
    s = s.replace("ver == 1 ? .3125 : ver == 2 ? .5 : .15625", "cut")
    s = s.replace(
        "cells > 500000 || steps >18000000", "cells > 140000 || steps >7500000"
    )
    s = s.replace(
        "  ++cells;",
        r"""  if (!(++cells%25000)){printf("log %ld %ld %d %.6g %.6g %.6g\n",cells,steps,lev,s.x,P.x,H.x);fflush(stdout);}""",
    )
    s = s.replace(
        "min(4*h,max(.25*h,.5*abs(s.x-peak)))",
        "min(4*h,max(.21875*h,.5*abs(s.x-peak)))",
    )
    s = (
        s[: s.index("  ver=1;")]
        + r"""  assert(0<=n&&n<=9&&power>=8&&power<=24);
  ver=2;
  double r=ldexp(.5,-n);
  ref=3*r;
  beta=35./256;
  static const double tune[][4]={
   {.5,.25,0,.25},{.625,.5,.25,.3125},{.75,.5625,.4,.375},{.75,1.5625,.58,.375},
   {.75,3.375,.798,.4375},{1.,5.5,1.015,.4375},{1.25,7.75,1.185,.4375},
   {1.375,11.5,1.301,.5},{1.5,16.25,1.382,.5},{1.625,22,1.438,.5}};
  tilt=tune[n][0];shear=tune[n][1];peak=tune[n][2];cut=tune[n][3];
  lo=power/16.;
  upM=1.625;
  double t=min(16*r,.1875);
  assert(tilt>=0 && shear>=0 && shear*r<=.25 && 2*tilt*t<=.625);
  bool ok=cover(I(1.375,1.125),I(t,t),I(3*r,r));
  printf("power %d exponent %d cells %ld good %ld excluded %ld steps %ld depth %d\n",power,n,cells,proved,excluded,steps,depth);
  return !ok;
}
"""
    )
    return pin(s, "d8274d719dd42089882bb4498b82681b0f91dd2e18d7c1dcf31dad4c3352ac16")


def quadratic():
    s = affine()
    s = s.replace(
        "double shear, ref, lo, beta, tilt, upM;", "double ref,lo,beta,upM,theta;"
    )
    s = s.replace(
        "int ver; double peak,cut;",
        """int ver; double peak,cut;
const double* C;
I pred(I g,I H){
 I x=H-ref;
 return C[0]+g*(C[1]+C[3]*g+C[4]*x)+x*(C[2]+C[5]*x);
}""",
    )
    s = section(
        s,
        "  if (ver) {",
        "  u.h=",
        """  u.dlambda=0;
  u.drad=I(1.)/512.;
  u.slope=(2*(1-lam) - C[2] - C[4]*lam - 2*C[5]*(rad-ref))/512.;
""",
    )
    s = section(
        s,
        "  T one=R.point(1), G,",
        "  T g[36]",
        """  T one=R.point(1), G=input(lam,1),H=input(rad,2),X=R.plus(H,R.point(ref),-1);
  T D=R.plus(input(major,0),R.point(C[0]));
  D=R.plus(D,R.mul(G,R.plus(R.plus(R.point(C[1]),G,C[3]),X,C[4])));
  D=R.plus(D,R.mul(X,R.plus(R.point(C[2]),X,C[5])));
  T P=R.plus(H,G,-beta);
""",
    )
    s = section(
        s,
        "  I g, P, D;",
        "  I kv =",
        """  I g=v,P=H-beta*g,D=sg+pred(g,H);
  if(D.hi()<lo||D.lo()>upM||P.hi()<1./512||P.lo()>.75||(g+P).hi()<.0078125||(3*g).lo()>1||g.hi()<1./512) {
    ++excluded;return true;
  }
""",
    )
    s = s.replace(
        "I kv = 2 * g * P * D;",
        """I kv = 2*g*P*D;
  if(kv.lo()>.04388929){++excluded;return true;}""",
    )
    s = (
        s.replace(
            "  bool usable = kv.hi() < .041;",
            """  kv=impose(kv,I(.5,.5)*.0438893);
  bool usable = kv.hi() < .04388932;""",
        )
        .replace("double a = .375, b = .5;", "double a=343./1024,b=.5;")
        .replace("double c = .375;", "double c=343./1024;")
    )
    s = s.replace(
        "  double h=max(P.r,H.r*3);", "  double h=max(P.r,H.r*theta);"
    ).replace(
        "min(4*h,max(.21875*h,.5*abs(s.x-peak)))?s:P.r>=H.r*3",
        "min(4*h,max(.125*h,.25*abs(s.x-peak)))?s:P.r>=H.r*theta",
    )
    s = s.replace(
        "  } catch (Bad &) {\n  }\n  if (lev >",
        "  } catch (Bad &) {\n  } catch(Drop&){excluded++;return true;}\n  if (lev >",
    )
    s = s.replace(
        "  Pars c(m, 0.);", "  Pars c(m, 0.);\n  I z=m.hi(),cap=2*z*z*z*(1-z);"
    ).replace("(8 * G * G * G * L).lo() > 1", "(G*G*G*L-cap).lo()>0")
    s = s.replace(
        "  if ((U/c.z).lo() < -2.0)",
        """  I Hd=4*r-2*(p+h)/3, deriv=2*G-c.K/(G*G*G*sq(l));
  if(Hd.lo()>0 && deriv.lo()>0 && l.lo()>.75){
    I x=min(l.lo(),c.L0.lo()), A=(4*c.m*c.L0/3+c.J0*c.L0)/(x*x*x);
    I cap=(A*square(l-c.L0)+2*square(h)/3)/deriv;
    U=impose(U,-I(.5,.5)*cap.hi());
  }
  if ((U/c.z).lo() < -2.0)""",
    )
    s = s.replace(
        "cells > 140000 || steps >7500000", "cells > 500000 || steps >26000000"
    )
    s = section(
        s,
        "  static const double tune[][4]=",
        '  printf("power %d',
        """  static const double tune[][6]={
{0,0,0,0,0,0},
{0,0,0,0,0,0},
"""
        + FIT
        + """  };
  C=tune[n];peak=0.;
  static const double scales[]={1.,1.,1.,1.25,2.,3.,3.,4.,5.,7.};
  theta=scales[n];
  cut=n==0?.25:n<=2?.375:n==3?.40625:n<=5?.4375:.5;
  lo=power/16.;
  upM=1.625;
  double t=min(16*r,.1875);
  I g(t,t),H(3*r,r),f=pred(g,H);
  assert(f.lo()>-.375&&f.hi()<2.5);
  bool ok=cover(I(0.,2.),g,H);
""",
    )
    s = (
        s.replace("v > 8       ? .015625", "v > 9       ? .015625")
        .replace("v > 3     ? .03125", "v > 4     ? .03125")
        .replace("v > 1.75  ? .0625", "v > 2.5   ? .0625")
        .replace("v > 1.125 ? .125", "v > 1.5   ? .125")
    )
    return pin(s, "23c24943834935d4ef873e7b60e4948eae8108957cdf33e59e5a83f00ba4cb07")


def lower():
    s = quadratic()
    s = sub(s, "if(D.hi()<lo", "if((P+D).hi()<.25||D.hi()<lo")
    s = sub(s, "k < 340", "k < 400")
    s = sub(s, "power>=8&&power<=24", "(power==1||(power>=8&&power<=16))")
    s = sub(s, "lo=power/16.;", "lo=power==1?1./512:power/16.;")
    s = sub(s, "upM=1.625;", "upM=1.;")
    s = sub(s, "assert(f.lo()>-.375&&f.hi()<2.5);", "assert(f.lo()>-1&&f.hi()<2.);")
    s = sub(s, "n<=5?.4375:.5", "n<=4?.4375:.5")
    s = sub(
        s, "cells > 500000 || steps >26000000", "cells > 1250000 || steps >70000000"
    )
    return pin(s, "ef3ae058426ac003416ea6dd8f4362f7ab816fb9972c8bc3c59df6c3c806fc40")


def slice5():
    s = lower()
    s = sub(
        s,
        "assert(0<=n&&n<=9&&(power==1||(power>=8&&power<=16)));",
        "assert(n==5&&0<=power&&power<4);",
    )
    s = sub(s, "lo=power==1?1./512:power/16.;", "lo=1./512;")
    s = sub(
        s,
        "I g(t,t),H(3*r,r),f=pred(g,H);",
        "I g((1+2*power)*t/4,t/4),H(3*r,r),f=pred(g,H);",
    )
    return pin(s, "0659c19be358652e506b18875cac1905b3c09e14e6369a1cacae5bbcffd6a184")


def margins():
    beta = Q(35, 256)
    assert Q(3, 4) + beta / 3 < 1
    assert (1 << 9) == 512
    for n in range(1, 10):
        r = Q(1, 2 ** (n + 1))
        assert min(Q(1, 3), 4 * r / beta) <= 2 * min(16 * r, Q(3, 16))
    # Affine chart has s=D+tilt*g+shear*(H-3r).
    assert Q(1, 2) - Q(1, 4) >= Q(1, 4)
    assert Q(13, 8) + Q(1, 4) + Q(5, 8) <= Q(5, 2)
    # Quadratic chart has s=D-pred(g,H).
    assert Q(1, 2) - Q(5, 2) >= -2
    assert Q(13, 8) + Q(3, 8) <= 2

    def k(m):
        return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)

    assert k(Q(3, 8)) > Q(".041")
    assert k(Q(343, 1024)) > Q(".04388932")

    assert k((1 + Q(81, 1024) ** 2) / 3) < Q(".04388929")
    # Lower chart s=D-pred in [-2,2], with D in [1/512,1].
    assert Q(1, 512) - 2 >= -2
    assert Q(1) + 1 <= 2
    assert Q(1, 16) - Q(35, 256) / 3 == Q(13, 768)
    assert Q(4, 9) - Q(4, 3) * Q(13, 768) == Q(27, 64)
    # The four centered intervals at shell 5 cover [0,2t].
    t = Q(3, 16)
    spans = [
        ((1 + 2 * j) * t / 4 - t / 4, (1 + 2 * j) * t / 4 + t / 4) for j in range(4)
    ]
    assert spans == [(j * t / 2, (j + 1) * t / 2) for j in range(4)]


def wider():
    # Same estimates and parameters, larger per-shell work limits.
    s = sub(affine(), "140000 || steps >7500000", "350000 || steps >16000000")
    return pin(s, "82c0d8994316cd29ab93fcc5cbcf7b877a09391a2d64d337397bfcff29a36ddc")


def tasks():
    # (chart, n, parameter). Upper charts use the lower D endpoint in sixteenths.
    # Lower chart and slice5 instead cover D from 1/512 through 1.
    keys = [("quadratic", n, 16) for n in (6, 5, 7)]
    keys += [("affine", n, 16) for n in (8, 9)]
    keys += [("wider", 4, 14), ("affine", 3, 12), ("affine", 2, 11), ("affine", 1, 11)]
    assert sorted(n for _, n, d in keys) == list(range(1, 10))
    keys += [("lower", n, 1) for n in range(6, 10)]
    keys += [("slice5", 5, j) for j in range(4)]
    return keys


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--source", choices=("affine", "quadratic", "lower", "slice5", "wider")
    )
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--tile", type=int, choices=range(1, 10))
    opts = parser.parse_args()
    if not __debug__ or opts.jobs < 1:
        parser.error("Enable assertions and use a positive number of jobs")
    margins()
    codes = {
        "affine": affine(),
        "quadratic": quadratic(),
        "lower": lower(),
        "slice5": slice5(),
        "wider": wider(),
    }
    if opts.source:
        print(codes[opts.source], end="")
        return
    keys = tasks()
    if opts.tile is not None:
        keys = [key for key in keys if key[1] == opts.tile]
    with TemporaryDirectory() as td, ThreadPoolExecutor(opts.jobs) as pool:
        total = Counter()
        bins = {}
        for name in sorted(set(a for a, n, d in keys)):
            cpp = Path(td) / (name + ".cpp")
            cpp.write_text(codes[name])
            bins[name] = cpp.with_suffix("")
            compile_cpp(cpp, bins[name])
        for key, (counts, depth) in zip(
            keys, pool.map(lambda key: check(bins[key[0]], key[1:]), keys)
        ):
            total.update(counts)
            print("PASS", key, dict(counts), "depth", depth, flush=True)
        print("PASS", len(keys), "tiles", dict(total), flush=True)


if __name__ == "__main__":
    main()
