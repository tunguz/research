"""Verify the upper initial-pressure region. See interior_geometry.md."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import contact_interval
from halfline_vertex import compile_cpp, sub, section


def source():
    s = contact_interval.source()
    # Use the incoming tests on the polynomial state as in interior_warp.
    s = sub(s, "G.lo() < .3)", "G.lo() < .24)")
    s = section(
        s,
        "  if ((U / c.z).lo()",
        "  I t = c.J0",
        """  if ((U/c.z).lo() < -2.0) return false;
  if (U.lo()>0) throw Drop{};
  U=impose(U,I(.5,.5)*U.lo());
""",
    )
    s = section(
        s,
        "  if (R.lo() < .800001",
        "  auto energy",
        """  if (R.lo() < -1.1 || R.hi()>1.249999) return false;
""",
    )
    s = sub(s, "  if (e2 > .036099)\n    return false;", "")
    early = Path(__file__).with_name("halfline_interval.cpp").read_text()
    early = early[early.index("    I B=Z+") : early.index("  } catch(Bad&) {}")]
    s = sub(
        s,
        "  I lambda = dK",
        """  if (R.hi()<1.20 && E.mag()<1.5) {
    I M=-U/c.z, P=k*p/c.z;
    double cap=M.hi();
    if(cap<=0.) throw Drop{};
    I b=c.m*(1-c.m)/(2-c.m);
    I dE=de/c.z;
"""
        + early
        + """
  }
  if ((U/c.z).lo()<-.299999 || R.lo()<.800001 || e2>.036099) return false;
  I lambda = dK""",
    )
    s = section(
        s,
        "  double a0 =",
        "  double x = a.x;",
        """  double h=max(P.r,H.r*3);
 I &a=s.r>min(4*h,max(.25*h,.5*abs(s.x-peak)))?s:P.r>=H.r*3?P:H;
""",
    )
    s = sub(
        s,
        "Y.lo() > .0078125 ||\n        (g + Y).lo() > .0078125",
        "Y.lo()>4 || (g+Y).hi()<.0078125 || g.lo()>.5",
    )
    s = sub(s, "cells > 400000", "cells > 500000 || steps >18000000")
    s = sub(s, "int ver;", "int ver; double peak;")
    s = s[:s.index("  if (power < 0)")] + r"""  ver=1;
  double r=ldexp(.5,-n);
  ref=3*r;
  beta=109./256;
  peak=0.;
  tilt=3.75;
  shear=round(2.5*pow(ref,-.382))-2;
  if (shear<0.) shear=0.;
  if(n>=3){
    static const double tune[][3]={{1.25,5,1.11},{1.625,6.25,1.62},{1.875,8,1.95},{2.25,10.25,2.16},{2.5,13.25,2.295},{2.875,17.25,2.381},{3.,22.5,2.438}};
    tilt=tune[n-3][0];shear=tune[n-3][1];peak=tune[n-3][2];
  }
  lo=power/16.;
  upM=2.75;
  double t=min(8*r,.25);
  bool ok=cover(I(2.5,3),I(t,t),I(3*r,r));
  printf("power %d exponent %d cells %ld good %ld excluded %ld steps %ld "
           "depth %d\n",
           power,n,cells,proved,excluded,steps,depth);
    return !ok;
}
"""
    if sha256(s.encode()).hexdigest() != (
        "114ce2d09a89fe09a6c52c8fba08801f1b274a42a4d145d2c32dcdd898194cae"
    ):
        raise RuntimeError("Review changes in the interval solver")
    return sub(
        s, "  bool ok=cover(I(2.5,3)",
        """  assert(-2<=n && n<=9 && 8<=power && power<=24);
  assert(tilt>=0 && shear>=0 && shear*r<=.5 && 2*tilt*t<=2);
  bool ok=cover(I(2.5,3)""",
    )


def margins():
    beta = Q(109, 256)
    assert beta / 128 > Q(1, 512) and 4 + beta / 2 < 8
    assert 4 / beta < 16
    assert Q(1, 2) - Q(1, 2) >= Q(-1, 2)
    assert Q(11, 4) + Q(1, 2) + 2 <= Q(11, 2)
    assert Q(8) * Q(3, 8)**3 * Q(5, 8)**2 * Q(1, 4) > Q(41, 1000)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source", action="store_true")
    parser.add_argument("--tile", type=int, choices=range(-2, 10))
    args = parser.parse_args()
    if not __debug__:
        parser.error("Enable assertions")
    margins()
    s = source()
    if args.source:
        print(s, end="")
        return
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "pressure"
        cpp = exe.with_suffix(".cpp")
        cpp.write_text(s)
        compile_cpp(cpp, exe)
        total, depth = Counter(), 0
        for n in [args.tile] if args.tile is not None else range(-2, 10):
            threshold = 8 if n <= 0 else 12 if n == 1 else 16 if n == 2 else 24
            counts, d = contact_interval.check(exe, (n, threshold))
            print(n, dict(counts), "depth", d, flush=True)
            total += counts
            depth = max(d, depth)
        print("PASS", dict(total), "max depth", depth)


if __name__ == "__main__":
    main()
