"""Check the low-warp interval cover of interior_warp.md using a quadratic shear."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run, Popen, PIPE
from tempfile import TemporaryDirectory

import contact_middle as base
from halfline_vertex import sub, section, compile_cpp


def source():
    # Retain the germ, interval operations, variation and polynomial flow.
    s = base.source()
    s = section(
        s,
        "// Sheared inputs",
        "Box seed(",
        """constexpr double surf[176][6]={
"""
        + Path(__file__).with_suffix(".inc").read_text()
        + """};
const double *C;
double g0, P0;
I pred(I g,I P){
 I x=g-g0,y=P-P0;
 return C[0]+x*(C[1]+C[3]*x+C[4]*y)+y*(C[2]+C[5]*y);
}
""",
    )
    s = section(
        s,
        "  if (ver) {",
        "  u.h=",
        """  u.slope=0.;u.dlambda=1.;
  u.drad=2.*(1.-major)-C[2]-C[4]*(major-g0)-2*C[5]*(lam-P0);
""",
    )
    s = section(
        s,
        "  T one=R.point",
        "  T g[36]",
        """  T one=R.point(1), G=input(major,0), P=input(lam,1);
  T gx=R.plus(G,R.point(g0),-1), px=R.plus(P,R.point(P0),-1);
  T D=R.plus(input(rad,2), R.point(C[0]));
  D=R.plus(D,R.mul(gx,R.plus(R.plus(R.point(C[1]),gx,C[3]),px,C[4])));
  D=R.plus(D,R.mul(px,R.plus(R.point(C[2]),px,C[5])));
""",
    )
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
    s = sub(
        s,
        """  if (e2 > .036099)
    return false;""",
        "",
    )
    early = Path(__file__).with_name("halfline_interval.cpp").read_text()
    if (
        sha256(early.encode()).hexdigest()
        != "6c715255571436f461a13d44574cc42d3645520f3fbcadae4574592d1be98c0c"
    ):
        raise RuntimeError("Review the changed incoming cones")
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
    s = sub(s, "double a = .375, b", "double a = 343./1024, b")
    s = sub(s, "double c = .375;", "double c = 343./1024;")
    s = section(
        s,
        "bool trial(",
        "  for (k = 0;",
        """bool trial(I g, I P, I s, int &k) {
  I D=s+pred(g,P);
  if (D.hi()<=0 || D.lo()>4 || (P+D).hi()<.25 || g.hi()<.333333333333333 || (g*g*P).lo() >=7./128){
   excluded++; return true;
  }
  D=impose(D,I(2.,2.));
  I kv=2*g*P*D;
  if(kv.lo()>.04388929 || (6*g*P-4*P+P*P/g+2*D).hi()<0){
    excluded++;return true;
  }
  bool usable=kv.hi()<.04388932;
  I m=usable?mBound(kv):I(.5);
  if(usable){
   int j=max(0,(int)(256*m.lo()));
   int n=j<88?32:j==88?26:j==89?24:j==90?22:j==91?20:j<=93?18:j<=95?16:14;
   I upper=I(m.hi());
   if(((g*g*P)-2*upper*upper*upper*(1-upper)*n/32).lo()>0){excluded++;return true;}
  }
  Pars c(m, 0.);
  I dK = 2*g*(D+2*(1-g)*P);
  auto q=seed(g,P,s,24,.375);
""",
    )
    s = section(
        s,
        "bool cover(",
        "int main(",
        """bool cover(I g,I P,I s,int lev=0){
 depth=max(depth,lev);
 ++cells;
 int k=0;
 try{
   if(trial(g,P,s,k))return true;
 } catch(Bad&){}
 if(lev>48||cells>50000){
  printf("FAIL %.12g+%.3g %.12g+%.3g %.12g+%.3g k=%d ",g.x,g.r,P.x,P.r,s.x,s.r,k);return false;
 }
 double h=max(g.r, P.r*.72);
 I &a=s.r>min(5*h,max(.045*h,.10*abs(s.x)))?s:g.r>=P.r*.72?g:P;
 double x=a.x;
 a.r*=.5;
 for(int i:{-1,1}){
  a.x=x+i*a.r;
  assert(a.x-x==i*a.r);
  if(!cover(g,P,s,lev+1))return false;
 }
 return true;
}
}
""",
    )
    s = (
        s[: s.index("  assert(argc")]
        + """  assert(argc == 3);
  assert(std::fegetround() == FE_TONEAREST);
  volatile double half = std::numeric_limits<double>::min() / 2;
  assert(half > 0. && half + half == std::numeric_limits<double>::min());
  int i=atoi(argv[1]),j=atoi(argv[2]);
  assert(i>=0&&i<11&&j>=0&&j<16);
  g0=.5-(2*i+1)/128.;P0=(2*j+1)/64.;C=surf[16*i+j];
  I g(g0,1./128),P(P0,1./64), d=pred(g,P);
  assert(d.lo()>0&&d.hi()<1);
  bool ok=cover(g,P,I(1.5,2.5));
  printf("power %d exponent %d cells %ld good %ld excluded %ld steps %ld depth %d\\\\n",j,i,cells,proved,excluded,steps,depth);
  return !ok;
}
"""
    )
    s = s.replace("\\\\n", "\\n")
    if (
        sha256(s.encode()).hexdigest()
        != "dd04070b1cbbecc426d8868c760da665f9e6a63be8472e2b6162d4a3f2b94bdc"
    ):
        raise RuntimeError("Review changes to the certified translation unit")
    return s


def improved():
    """Add the running volume bound on the lower warp tiles."""
    s = source()
    s = sub(
        s,
        "  I kv=2*g*P*D;",
        """  I x=g-g0,y=P-P0, fg=C[1]+2*C[3]*x+C[4]*y, fp=C[2]+C[4]*x+2*C[5]*y;
  I Dall=s+pred(g,P), k0=2*I(g.x)*I(P.x)*(I(s.x)+pred(I(g.x),I(P.x)));
  I kg=2*P*(Dall+g*fg),kp=2*g*(Dall+P*fp),ks=2*g*P;
  I kv=impose(2*g*P*D,k0+kg*I(0,g.r)+kp*I(0,P.r)+ks*I(0,s.r));
""",
    )
    s = sub(
        s, " } catch(Bad&){}", " } catch(Bad&){} catch(Drop&){excluded++;return true;}"
    )
    s = sub(
        s,
        "  if ((U/c.z).lo() < -2.0) return false;",
        """  I H=4*r-2*(p+h)/3, deriv=2*G-c.K/(G*G*G*sq(l));
  if(H.lo()>0 && deriv.lo()>0 && l.lo()>.75){
    I x=min(l.lo(), c.L0.lo()), A=(4*c.m*c.L0/3+c.J0*c.L0)/(x*x*x);
    I cap=(A*square(l-c.L0)+2*square(h)/3)/deriv;
    U=impose(U,-I(.5,.5)*cap.hi());
  }
  if ((U/c.z).lo() < -2.0) return false;""",
    )
    s = sub(
        s,
        "  bool usable=kv.hi()<.04388932;",
        """  kv=impose(kv,I(.5,.5)*.0438893);
  bool usable=kv.hi()<.04388932;""",
    )
    s = sub(
        s,
        "  Pars c(m, 0.);",
        """  Pars c(m, 0.);
  I u=m.hi(), cap=2*u*u*u*(1-u);""",
    )
    s = sub(s, "(8 * G * G * G * L).lo() > 1", "(G * G * G * L-cap).lo() > 0")
    if (
        sha256(s.encode()).hexdigest()
        != "7d470039ecf9c47a8772d7b6446ec71e7b22dc7ad17ecff080137764c4e9da19"
    ):
        raise RuntimeError("Review changes to the strengthened checker")
    return s


def angular(kind):
    """Change the third variable to angular deficit on the two hardest tiles."""
    s = improved()
    s = section(
        s,
        "  u.drad=2.*(1.-major)",
        "  u.h=",
        """  u.drad=-((.0438893-rad)/lam+4*major*lam*(1-major));
""",
    )
    s = section(
        s,
        "  T gx=R.plus",
        "  T g[36]",
        """  T D=R.mul(R.plus(R.point(.0438893), input(rad,2),-1), R.pow(R.scale(R.mul(G,P),2)));
""",
    )
    s = section(
        s,
        "  I D=s+pred(g,P);",
        "  if(kv.lo()>.04388929",
        """  I kv=.0438893-s;
  I D=kv/(2*g*P);
  if(g.hi()<.333333333333333 || (g*g*P).lo()>=7./128 || (2*(1-g)*(P-g)-D).lo()>=0){
    excluded++;return true;
  }
  I floorK=I(32)/729-square(P-I(4)/9)*(P+I(2)/9)-6*square(g-I(1)/3)*square(P);
  if((floorK-kv).lo()>0){excluded++;return true;}
""",
    )
    s = sub(s, "k < 340", "k < 700")
    s = sub(s, "cells>50000", "cells>120000")
    s = sub(
        s,
        "++cells;",
        r"""++cells;
 if(cells%4000==0){printf("trace %d %d %ld g=%.7g+%.3g p=%.7g+%.3g s=%.7g+%.3g k=%ld\n",int((g0-.5)*-64),int(P0*32),cells,g.x,g.r,P.x,P.r,s.x,s.r,steps);fflush(stdout);}""",
    )
    s = sub(
        s,
        "s.r>min(5*h,max(.045*h,.10*abs(s.x)))",
        "s.r>min(.06*h,max(.001*h,.045*abs(s.x)))",
    )
    s = sub(s, "bool ok=cover(g,P,I(1.5,2.5));", "bool ok=cover(g,P,I(1./32,1./32));")
    if kind != "high":
        s = sub(s, "v > 1.125 ? .125", "v > 1.50  ? .125")
        s = sub(s, "k < 700", "k < 480")
        s = sub(
            s,
            "s.r>min(.06*h,max(.001*h,.045*abs(s.x)))",
            "s.r>min(.06*h,max(.002*h,.02*abs(s.x)))",
        )
        s = sub(s, "  assert(argc == 3);", "  assert(argc == 4);")
        s = sub(
            s,
            "bool ok=cover(g,P,I(1./32,1./32));",
            """int k=atoi(argv[3]);assert(k>=0&&k<=16);
  double t=k==0?0x1p-17:std::ldexp(1.,-k-1);
  bool ok=cover(g,P,I(k==0?t:3*t,t));""",
        )
    if kind in ("suffix", "last"):
        s = sub(s, "P(P0,1./64)", "P(P0+1./128,1./128)")
    if kind in ("bridge", "corner"):
        s = sub(
            s, "I g(g0,1./128),P(P0,1./64)", "I g(g0+1./256,1./256),P(P0-1./256,1./256)"
        )
    if kind == "last":
        s = sub(s, "I g(g0,1./128)", "I g(g0+1./256,1./256)")
    if kind == "corner":
        s = sub(s, "I g(g0+1./256,1./256)", "I g(175./512,1./512)")
    signatures = {
        "corner": "4db9153d0eb2fff95d478c4a80a5bb450a5f64abf867bc4a7cf52a4a20291d7a",
        "last": "c2d93e332d1028ff5b721f4be9771c63055ed6486115fdd546b695317fd1fecc",
        "high": "e1fa045543de0f0552e74b987ae7d103a8890e04d3258346299eb9be88374c8a",
        "suffix": "d784c1ac456dbb039655eecc4fe83d538aa38ce29864c6327330da44d0a5ef8d",
        "bridge": "3748866acb8ce3ac612660c6c5f251a57e1967ed4a62cdeaa514a65bdd739c39",
        "slices": "6c1bb36203ce66993652f668d4c6263e2131b6ba1e1fba7ac4b71d7a66328bac",
    }
    if sha256(s.encode()).hexdigest() != signatures[kind]:
        raise RuntimeError("Review the angular translation unit")
    return s


def use_improved(i, j):
    return i > 7 or (i == 7 and j >= 8)


def parse(line, key):
    data = line.split()
    if (
        data[::2] != "power exponent cells good excluded steps depth".split()
        or len(data) != 14
    ):
        raise ValueError(line)
    j, i, n, good, excluded, steps, depth = map(int, data[1::2])
    if (
        key != (i, j)
        or n != 2 * (good + excluded) - 1
        or n <= 0
        or min(good, excluded, steps, depth) < 0
    ):
        raise ValueError(line)
    return Counter(nodes=n, good=good, excluded=excluded, steps=steps), depth


def check(exe, key):
    r = run([exe, *map(str, key)], capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError((key, r.stdout, r.stderr))
    return parse(r.stdout, key)


def reached(line, key, kind, k):
    # A trace with its entire interval beyond the dyadic target can
    # only occur after the full preceding subtree has been certified.
    vals = line.split()
    if (
        len(vals) != 8
        or vals[0] != "trace"
        or tuple(map(int, vals[1:3])) != key
        or not vals[4].startswith("g=")
        or not vals[5].startswith("p=")
        or not vals[6].startswith("s=")
    ):
        raise ValueError(line)

    def lower(index):
        x, r = map(Q, vals[index][2:].split("+"))
        return x - Q(1, 1000000) - Q(101, 100) * r

    if kind == "high":
        x, r = map(Q, vals[6][2:].split("+"))
        return 99 * x - 101 * r > 100 * Q(1, 2**k)
    if kind == "bridge":
        return lower(4) > Q(87, 256)
    if kind == "slices" and k == 16:
        return lower(5) > Q(27, 64)
    if kind == "slices" and k == 0:
        return lower(4) > Q(43, 128) and lower(5) > Q(53, 128)
    return False


def angular_check(executables, spec):
    kind, j, k = spec
    key = (10, j)
    command = [executables[kind], "10", str(j)]
    if kind != "high":
        command.append(str(k))
    with Popen(command, stdout=PIPE, text=True) as proc:
        try:
            for line in proc.stdout:
                if line.startswith("trace "):
                    if reached(line, key, kind, k):
                        return ("certified prefix", line.strip())
                else:
                    counts = parse(line, key)
                    if proc.wait() != 0:
                        raise RuntimeError(line)
                    return counts
            raise RuntimeError((spec, "incomplete cover"))
        finally:
            if proc.poll() is None:
                proc.terminate()


ANGULAR = [
    ("high", 12, 14),
    ("slices", 13, 16),
    ("slices", 13, 0),
    ("corner", 13, 0),
    ("last", 13, 0),
    ("bridge", 13, 0),
    ("suffix", 13, 16),
    ("slices", 13, 15),
]


def audit_cover():
    """Check all prefix split margins and the resulting closed rectangles."""
    # Separations comfortably exceed the errors from the binary constants.
    eps = Q(1, 10**10)
    h = Q("0.72") / 64
    for power in range(4, 14):
        r = Q(1, 2 ** (power + 1))
        assert r > min(Q(".06") * h, max(Q(".001") * h, Q(".045") * r)) + eps
    for rg, rp, axes in [(Q(1, 128), Q(1, 64), "PgP"), (Q(1, 256), Q(1, 256), "g")]:
        for axis in axes:
            h = max(rg, Q(".72") * rp)
            assert Q(".002") * h > Q(1, 2**17) + eps
            if axis == "g":
                assert rg > Q(".72") * rp + eps
                rg /= 2
            else:
                assert Q(".72") * rp > rg + eps
                rp /= 2
    # Coordinates are 256g, 128P and 65536s. The lower children
    # precede the trace-guarded nodes in the cited tree traversals.
    regions = {
        ("high", 12, 14): [(84, 88, 48, 52, 0, 4)],
        ("slices", 13, 15): [(84, 88, 52, 56, 2, 4)],
        ("slices", 13, 16): [(84, 88, 52, 54, 1, 2)],
        ("suffix", 13, 16): [(84, 88, 54, 56, 1, 2)],
        ("slices", 13, 0): [(84, 88, 52, 53, 0, 1), (84, 86, 53, 54, 0, 1)],
        ("bridge", 13, 0): [(86, 87, 53, 54, 0, 1)],
        ("corner", 13, 0): [(87, 88, 53, 54, 0, 1)],
        ("last", 13, 0): [(86, 88, 54, 56, 0, 1)],
    }
    assert set(regions) == set(ANGULAR) and len(regions) == len(ANGULAR)
    for g in range(84, 88):
        for p in range(48, 56):
            for r in range(4):
                count = sum(
                    a <= g < b and c <= p < d and e <= r < f
                    for task in ANGULAR
                    for a, b, c, d, e, f in regions[task]
                )
                assert count == int(not (g < 86 and p >= 54 and r == 0))


def run_angular(jobs):
    specs = ANGULAR
    with TemporaryDirectory() as td, ThreadPoolExecutor(jobs) as pool:
        executables = {}
        for kind in sorted({spec[0] for spec in specs}):
            src = Path(td) / (kind + ".cpp")
            src.write_text(angular(kind))
            executables[kind] = src.with_suffix("")
            compile_cpp(src, executables[kind])
        for spec, result in zip(
            specs, pool.map(lambda spec: angular_check(executables, spec), specs)
        ):
            print("PASS", spec, result, flush=True)


def margins():
    def ang(m):
        return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)

    assert (
        ang((1 + Q(81, 1024) ** 2) / 3)
        < Q("0.04388929")
        < Q("0.04388930")
        < Q("0.04388932")
        < ang(Q(343, 1024))
    )
    assert Q("0.04388929") < Q(0.0438893) < Q("0.043889301")
    assert Q("0.043889301") - Q(1, 16384) < ang(Q(348, 1024))
    assert Q("0.04388929") - Q(1, 65536) > ang(Q(1381, 4096))
    assert Q(7, 128) * 9 < Q(1, 2)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--source",
        choices=(
            "basic",
            "improved",
            "high",
            "slices",
            "suffix",
            "bridge",
            "last",
            "corner",
        ),
    )
    parser.add_argument("--part", choices=("warp", "angular", "both"), default="both")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--tile", type=int, nargs=2, metavar=("I", "J"))
    opts = parser.parse_args()
    if not __debug__ or opts.jobs < 1:
        parser.error("Enable assertions and select positive jobs")
    margins()
    audit_cover()
    if opts.source:
        code = {"basic": source, "improved": improved}.get(
            opts.source, lambda: angular(opts.source)
        )
        print(code(), end="")
        return
    if opts.part in ("angular", "both") and not opts.tile:
        run_angular(opts.jobs)
        if opts.part == "angular":
            return
    tasks = [
        (i, j) for i in range(11) for j in range(16) if i < 10 or j not in (12, 13)
    ]
    if opts.tile:
        i, j = opts.tile
        if (i, j) not in tasks:
            parser.error(
                "Choose a warp tile or use --part angular for (10,12) and (10,13)"
            )
        tasks = [(i, j)]
    with TemporaryDirectory() as td, ThreadPoolExecutor(opts.jobs) as pool:
        executables = {}
        for variant in sorted({use_improved(*t) for t in tasks}):
            src = Path(td) / ("improved.cpp" if variant else "basic.cpp")
            src.write_text((improved if variant else source)())
            executables[variant] = src.with_suffix("")
            compile_cpp(src, executables[variant])
        total = Counter()
        deepest = 0

        def verify(key):
            return check(executables[use_improved(*key)], key)

        for key, (counts, depth) in zip(tasks, pool.map(verify, tasks)):
            total.update(counts)
            deepest = max(deepest, depth)
            print("PASS", key, dict(counts), "depth", depth, flush=True)
        print("PASS", len(tasks), "tiles", dict(total), "depth", deepest)


if __name__ == "__main__":
    main()
