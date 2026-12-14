"""Large-X transversality in LARGE_X.md (Clang C++20)."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import negative_jets as base
import trijet


def exp_bounds(x):
    assert 0 <= x <= 4
    low = sum(x**k / factorial(k) for k in range(24))
    return low, low + x**24 / factorial(24) / (1 - x / 25)


def margins():
    # P = 2m(1-m)/X², K = 8m³(1-m)²(1-2m), eta = 4(1-m)(1-2m)/t.
    assert Q(1, 6) + Q(23, 64) == Q(101, 192)
    assert exp_bounds(Q(4))[1] < 64
    assert Q(32, 729) < Q(".043896")
    assert Q(".1796875") * 2 == Q(23, 64)
    # Wider X range. V >= 192 log(2)/101, V <= 4.
    assert Q(192, 101) * Q(2, 3) > 1
    assert Q(32, 9) ** 101 < 2**192
    assert exp_bounds(Q(2, 3))[1] < 2
    w = Q(3, 8)
    assert 3 * w - 1 == Q(1, 8)
    assert w * 2 / 8 > Q(1, 16)
    assert 2 * w**3 * (1 - w) / 64 > Q(1, 1024)
    assert 4 * (1 - w) * (1 - 2 * w) * 64 == 40
    assert Q(1, 8) * 16 + 20 < 32
    # Intermediate X range.
    u = Q(7, 16)
    assert 8 * u**3 * (1 - u) ** 2 * (1 - 2 * u) < Q(".03")
    assert exp_bounds(6 * (3 * u - 1))[0] > Q(32, 5)
    assert u * Q(3, 2) / 8 > Q(1, 16)
    assert Q(".12") < 2 * u * (1 - u) / 4 and Q(2, 9) < Q(".23")
    assert 4 * (1 - u) * (1 - 2 * u) * 64 == 18
    assert Q(2, 9) * 16 + 9 < 16
    assert exp_bounds(Q(1, 6))[1] < Q(3, 2)
    assert Q("-.1171875") - Q(".2421875") == -Q(23, 64)
    assert Q("-.1171875") + Q(".2421875") == Q(1, 8)
    print("PASS exact margins")


def source(part):
    mid = part.startswith("middle")
    s = base.band()
    if (
        sha256(s.encode()).hexdigest()
        != "e2a5bc7c633545a0744a3ffdb646b720150d65886f54e7e0b2ef685bef6dfc2a"
    ):
        raise ValueError("Reference changed")

    def sub(a, b, n=1):
        nonlocal s
        if s.count(a) != n:
            raise ValueError((s.count(a), a))
        s = s.replace(a, b)

    sub(
        "I Cc(-.25,.25);",
        "I Cc(-.1171875,.2421875);" if mid else "I Cc(-.1796875,.1796875);",
    )
    sub(".132", ".15625" if mid else ".28125", 2)
    sub("G.hi()<.1875", "G.hi()<.0625")
    sub("J.lo()>3", "J.lo()>18" if mid else "J.lo()>40")
    sub("K.lo()>.015625", "K.lo()>.03" if mid else "K.lo()>.043896")
    sub("P.hi()<.00390625", "P.hi()<.12" if mid else "P.hi()<.0009765625")
    sub("l=.46875", "l=.4375" if mid else "l=.375")
    sub("t.hi()<.049", "t.hi()<.015625")
    if mid:
        sub("P.lo()>.125", "P.lo()>.23")
        sub(
            "(4*P-2*m*(1-m)).lo()>0", "(9*P-8*m*(1-m)).lo()>0 || (4*P-2*m*(1-m)).hi()<0"
        )
    sub(
        "I alpha = root(t);",
        "I a1=root(root(t)), c2=root(root(a1)), b=root(root(c2));\n      I w=c2*b, alpha=a1*c2*b*b*b;",
    )
    sub("A - G * G * G * alpha", "A - G * G * G * w")
    sub("J * G * G * G * .5 * alpha", "J * G * G * G * .5 * w")
    sub("(V-5*z).hi()<0 || (V-6*z).lo()>0", "(V-6*z).hi()<0 || (V-8*z).lo()>0")
    sub(
        "n<3||n>15||i< -8||i>1",
        "n<1||n>15||i< -4||i>3" if mid else "n<1||n>15||i< -10||i>4",
    )
    if part.endswith("_cut"):
        first = s.index("bool cone(const Box &u")
        last = s.index("  auto [dr, Gt", first)
        s = (
            s[:first]
            + r"""
// Six state coordinates are R,G,a,L,W,N. Tightening W is conditional
// on stability. All estimates are local to the cone test.
I common(I x,I y){
  double l=max(x.lo(),y.lo()),h=min(x.hi(),y.hi());
  if(l>h)throw Drop{};
  return I(l)+I(.5,.5)*(I(h)-l);
}

I viaW(const Box& u,int i,I w){
  double num=0,den=0;
  for(int j=0;j<15;j++){
    double k=j<9?u.h[j]:u.r[j-9];
    double v=j<9?u.a[j][4]:u.b[j-9][4];
    double a=j<9?u.a[j][i]:u.b[j-9][i];
    num+=k*k*v*a;
    den+=k*k*v*v;
  }
  double b=den>1.e-50?num/den:0;
  I c=I(u.c[i])+b*(w-u.c[4]);
  double h=0;
  for(int j=0;j<15;j++){
    double k=j<9?u.h[j]:u.r[j-9];
    double v=j<9?u.a[j][4]:u.b[j-9][4];
    double a=j<9?u.a[j][i]:u.b[j-9][i];
    h+=k*(I(a)-b*I(v)).mag();
  }
  return c+I(0,wide(h));
}

bool cone(const Box &u,const Pars &c){
  auto [r,G,a,l,w,n]=u.state();
  if(l.lo()<=.65 || r.lo()<-.05 || r.hi()<.001 || w.lo()>.20 || a.mag()>.23)
    return false;
  w=common(w,I(.5,.5)*w.hi());
  for(int i=0;i<2;i++){
    r=common(r,viaW(u,0,w));
    G=common(G,viaW(u,1,w));
    a=common(a,viaW(u,2,w));
    l=common(l,viaW(u,3,w));
    I p=w/l,h=p-3*a;
    I j=4-l-6*G+4*r*p-2*(square(p)+p*h+square(h))/3;
    I den=4*r-2*(p+h)/3;
    if(den.lo()<=0 || (2*G-j).lo()<=0 || l.lo()<=.75)break;
    I x=min(l.lo(),c.L0.lo());
    I A=(4*c.m*c.L0/3+c.J0*c.L0)/(x*x*x);
    I upper=l*(A*square(l-c.L0)+2*square(h)/3)/den;
    w=common(w,I(.5,.5)*upper.hi());
  }
  if(r.lo()<.001 || (l-c.L0).mag()>.22)return false;
  I p=w/l,h=p-3*a;
  if(p.hi()>.15 || h.mag()>.25)return false;
"""
            + s[last:]
        )
        sub("(V-8*z).lo()>0", "(V-7*z).lo()>0")
        sub("++restarts > 750000", "++restarts > 150000")
    if part == "wide_cut":
        sub("++restarts > 150000", "++restarts > 600000")
        sub("I Cc(-.1796875,.1796875);", "I Cc(-.171875,.171875);")
        sub(
            "I a1=root(root(t)), c2=root(root(a1)), b=root(root(c2));\n      I w=c2*b, alpha=a1*c2*b*b*b;",
            "I a1=root(root(t)), w=root(root(root(a1)));\n      I alpha=a1*w*w*w;",
        )
        sub(
            "n<1||n>15||i< -10||i>4 || j < 0 || j >= 4",
            "n<10||n>11||i<0||i>7 || j<0 || j>3",
        )
        sub("double d = std::ldexp(1., i);", "double d=.125;")
        sub(
            "I((n + .5) / 16, 1. / 32), I((j + .5) * d * .5, d * .25),\n                I(1.5*d,.5*d)",
            "I((n+.5)/32,1./64),I((j+.5)*d,d*.5),\n                I(1+(i+.5)*d,.5*d)",
        )
    return s


def jobs(part):
    if part == "wide_cut":
        return [(n, i, j) for n in (10, 11) for i in range(8) for j in range(4)]
    irange = range(-4, 4) if part.startswith("middle") else range(-10, 5)
    omit = {"wide": [[5, 0, 0]], "middle": [[3, 1, 0], [4, 1, 0]]}
    fallback = [tuple(k) for k in omit[part.removesuffix("_cut")]]
    if part.endswith("_cut"):
        return fallback
    return [
        (n, i, j)
        for n in range(1, 16)
        for i in irange
        for j in range(4)
        if (n, i, j) not in fallback
    ]


def audit(rows, parts):
    for row in rows:
        if row.split()[0] not in parts:
            raise ValueError(row)
    for part in parts:
        print(part)
        trijet.audit(
            [r.split(maxsplit=1)[1] for r in rows if r.split()[0] == part], jobs(part)
        )


def grid_checks(choices):
    # Check parameter coverage independently of solver priority.
    for part, lo, hi in (("wide", -10, 4), ("middle", -4, 3)):
        full = {
            (n, i, j) for n in range(1, 16) for i in range(lo, hi + 1) for j in range(4)
        }
        covered = set(jobs(part))
        shifted = part + "_cut"
        additional = set(jobs(shifted)) if shifted in choices else set()
        if part == "wide" and (10, 0, 0) in additional:
            assert additional == {
                (n, i, j) for n in (10, 11) for i in range(8) for j in range(4)
            }
            assert Q(10, 32) == Q(5, 16) and Q(12, 32) == Q(6, 16)
            assert Q(4, 8) == Q(1, 2) and 1 + Q(8, 8) == 2
            assert 3 * Q(11, 32) - 1 == Q(1, 32)
            assert Q(1, 64) > Q(81, 2**32)
            additional = {(5, 0, 0)}
        assert not covered & additional
        assert covered | additional == full
    print("PASS grids and subdivisions")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    choices = ["wide", "middle", "wide_cut", "middle_cut"]
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--part", choices=choices)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    args = ap.parse_args()
    margins()
    grid_checks(choices)
    parts = (args.part,) if args.part else choices
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-large-x-") as tmp:
        folder = Path(tmp)
        if args.source:
            args.source.mkdir()
        for part in parts:
            cpp = (args.source or folder) / (part + ".cpp")
            cpp.write_text(source(part))
            if not args.source:
                compile_cpp(cpp, folder / part)
        if args.source:
            return

        def attempt(job):
            part, key = job
            res = run([folder / part, *map(str, key)], text=True, stdout=-1)
            if res.returncode or res.stdout.split()[:4] != ["PASS", *map(str, key)]:
                raise RuntimeError(
                    f"Unresolved {job}, exit {res.returncode}\n{res.stdout}"
                )
            return part + " " + res.stdout.strip()

        def priority(job):
            part, (n, i, j) = job
            return (j, abs(i) + abs(n - (5 if part == "wide" else 4)), n)

        targets = [(p, k) for p in parts for k in jobs(p)]
        ordered = sorted(targets, key=priority)
        with ThreadPoolExecutor(args.jobs) as pool:
            results = dict(zip(ordered, pool.map(attempt, ordered)))
        rows = [results[k] for k in targets]
        audit(rows, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
