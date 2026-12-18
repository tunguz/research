"""Check the g-axis cover in interior_axis.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from contact_middle import source as original, check
from halfline_vertex import compile_cpp, section, sub
import verify_jet_separation as scalar


def source():
    s = original()
    # Attempt the final incoming cone even at negative radial velocity.
    s = sub(s, "r.hi() < 0 || l.lo()", "l.lo()")
    s = sub(s, "if (R.lo() < .800001 || R.hi() > 1.249999)\n    return false;", "")
    s = sub(s, "if (e2 > .036099)\n    return false;", "")
    s = sub(
        s,
        "  I lambda = dK",
        r"""
    I P=k*p/c.z;
    I M=-U/c.z;
    I bound= -I(1.)/(1+c.m*(1-c.m)*M/(2-c.m));
    if(R.hi()<bound.lo()) throw Drop{};
    double cap=M.hi();
    if (M.hi()<0) throw Drop{};
    if (cap>0&&cap<.059999 && P.hi()<.080999&&E.mag()<.312499&&R.hi()<1.049999&&R.lo()>-1.1&& c.d.hi()<.709999) {
      M=impose(M,I(.5,.5)*cap);
      I b=c.m*(1-c.m)/(2-c.m);
      I B=Z+c.d*R*E/2, Y=P+1.5*c.d*E*B;
      I dE=de/c.z,dX=dU/c.z+1.5*c.z*E*dE,dB=dZ+c.d*(R*dE+E*dR)/2;
      I dY=dP+1.5*c.d*(B*dE+E*dB);
      I F=root(1-b*M), L=(1-1.5*b*M)/F;
      I D=dY+L*dX, T=Y*dR;
      // sharpen the difference D-T using the constraint
      I J=c.K/(G*G*G*sq(l));
      I pot=6*G+l+J-4;
      I rho=.5-c.a/3, w=expSmall(-chi);
      I Fr=square(w)*(6*rho*G+(1-3*rho)*l+(3*rho-2)*J+2*c.b*pot)/(2*c.z);
      I De=square(w)*(6*G-3*l+3*J-2*c.a*pot)/(2*c.z);
      I A=1.5*c.d*E*B;
      if (Fr.lo()>0) {
          I m=L/Fr;
          I force=dK*square(w)/(2*sq(c.z)*G*G*G*sq(l));
          I gap=((m-1)*P-A)*dR+(1+m*R)*dP+1.5*c.d*(B*dE+E*dB)+
              L*1.5*c.z*E*dE-m*(De*dE+3*Z*dZ+force);
          D=impose(D,T+gap);
      }
      I angular=(c.O2-c.z*square(R)/4)*square(dE)+square(dB);
      double u=D.lo();
      if(u>=1.e-32&&u<=1.e40){
        I limit=I(1.209999)-.45*root(I(cap))-.45*(1+R);
        if(dX.mag()<.799999*u && T.mag()<(limit*u).lo() &&
           angular.hi()*cap<.291599*u*u) return true;
      }
    }
    if (R.lo() < .800001 || R.hi() > 1.249999 || e2>.036099) return false;
  I lambda = dK""",
    )
    s = section(
        s,
        "    if (M.hi() < lo",
        "      excluded++;",
        r"""    if (M.hi() < lo || M.lo() > upM || Y.hi() <= 0 || Y.lo()>M.hi() || Y.lo()>2.75 || Y.hi()+M.hi()<.25 || (g + Y).hi()< .0078125) {
""",
    )
    s = section(
        s,
        "  auto q = seed(sg",
        "  for (k = 0;",
        r"""  auto q = seed(sg, v, H, 28, H.lo()>1.8 ? .1875 : ver == 1 ? .3125 : ver == 2 ? .375 : .15625);
""",
    )
    s = sub(
        s,
        "    if (maximum(q.r)",
        """    if(usable && (G*G*G*L-c.m*c.m*c.m*c.L0).lo()>0){excluded++;return true;}
    if (maximum(q.r)""",
    )
    s = section(
        s,
        "  ++cells;",
        "  int k = 0;",
        r"""  ++cells;if(cells%25000==0){printf("log %d %.6g %.6g %.6g %ld\n",lev,s.x,P.x,H.x,cells);fflush(stdout);}
""",
    )
    s = sub(s, "cells > 400000", "cells > 600000")
    s = section(
        s,
        "  double a0 =",
        "  I &a = s.r",
        r"""  double a0 = (H.x<.06?2.*pow(H.x, -.382):1.);
  double v = P.r * (H.x<.06?1.5*pow(H.x,.38):1.);
  if(ver==2&&beta<0&&fabs(s.x+ref-.75)<.0625){
    a0=std::min(1., .015625+8*fabs(H.x-.25));
    v*=.5;
  }
""",
    )
    s = (
        s[: s.index("  if (power < 0) {")]
        + r"""  if(power<0){
    assert(n>=-1&&n<=8&&(power==-1||power==-2));
    ver=-power;
    double r=ldexp(.5,-n);
    ref=3*r;
    beta=tilt=shear=0;
    lo=.125;
    upM=ver==1?2.75:4;
    double t=0x1p-10;
    if(n>=1&&n<=5&&ver==2) shear=tilt=1.;
    else if(n>=1&&n<=5&&ver==1) shear=tilt=1.;
    I st(2.125,2.375),g(t,t),H(3*r,r);
    if(ver==2&&(n==2||n==3)){
      beta=-.5;tilt=1.5;
      st=I(.75-ref,4.25);
      if(n==3) H=I(.171875,.078125);
    }
    bool ok=cover(st,g,H);
    printf("power %d exponent %d cells %ld good %ld excluded %ld steps %ld depth %d\n",power,n,cells,proved,excluded,steps,depth);
    return !ok;
  }
  return 1;
}
"""
    )
    if (
        sha256(s.encode()).hexdigest()
        != "baf0747219802188df18c13622fdb0d8aa211a27abcc4fb0c43dd99087100a96"
    ):
        raise ValueError("Unexpected axis solver")
    return s


def margins():
    angular = Q(27, 2**20)
    assert 2 * Q(9, 8) * Q(3, 512**2) == angular
    assert 2 * Q(1, 512) * Q(15, 16) * Q(1, 128) > angular
    assert 2 * Q(1, 512) * Q(7, 1024) > angular
    assert 2 * Q(1, 512) * Q(1, 64) * Q(3, 4) > angular
    assert Q(127, 2**22) > angular
    # Check projected intervals against every original shell, using the
    # union of the two adjacent shifted intervals for chart 2.
    for n in range(-1, 9):
        radius = Q(1, 2) ** (n + 1)
        for chart in [1, 2]:
            if chart == 2 and n in [2, 3]:
                assert Q(1, 8) - Q(1, 1024) >= Q(3, 32)
                lower, upper = (Q(1, 4), Q(1, 2)) if n == 2 else (Q(3, 32), Q(1, 4))
                center = Q(3, 4) - 3 * radius
                assert center - Q(17, 4) <= Q(1, 8) + lower - 3 * radius
                assert 4 + Q(3, 1024) + upper - 3 * radius <= center + Q(17, 4)
            else:
                shift = radius if 1 <= n <= 5 else 0
                assert -Q(1, 4) <= Q(1, 8) - shift
                assert 4 + shift + Q(1, 512) <= Q(9, 2)
    assert Q(1, 128) - Q(1, 512) > Q(1, 256)
    assert Q(".54") ** 2 > Q(".291599") * (1 + Q(1, 10**12))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--source", action="store_true")
    args = p.parse_args()
    if not __debug__ or args.jobs < 1:
        p.error("Enable assertions and use at least one worker")
    margins()
    code = source()
    if args.source:
        print(code, end="")
        return
    scalar.replay(
        scalar.source(),
        [(2, 0, 1, 144, 0), (2, 0, 144, 1, 0), (1, 0, 2, 120, 0), (1, 0, 120, 2, 0)],
    )
    keys = [(n, power) for n in [2, 3, 4, 5, 6, 7, 8, 1, 0, -1] for power in [-2, -1]]
    with TemporaryDirectory() as directory:
        exe = Path(directory) / "axis"
        src = exe.with_suffix(".cpp")
        src.write_text(code)
        compile_cpp(src, exe)
        with ThreadPoolExecutor(args.jobs) as pool:
            results = list(pool.map(lambda key: check(exe, key), keys))
        for chart in [-1, -2]:
            rows = [result for key, result in zip(keys, results) if key[1] == chart]
            print(
                "PASS chart",
                -chart,
                sum((v for v, _ in rows), Counter()),
                "depth",
                max(h for _, h in rows),
                flush=True,
            )


if __name__ == "__main__":
    main()
