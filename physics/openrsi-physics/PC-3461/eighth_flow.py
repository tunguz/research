"""Generate and replay the band and the interior strip of EIGHTH_FLOW.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import factorial
from hashlib import sha256
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import volume_cut
from middle_flow import compile_cpp
from tube import read


LABELS = (
    "axis",
    "middle",
    "high",
    "tilted",
    "volume",
    "extra",
    "late",
    "incoming",
    "half",
)
PARENT = {
    0: "9457b88cd9bd8aa28906f11c8acc5a343e48b370a5c96343960d57199ac78314",
    5: "fe56c5413e5bf775d44af7885b1fadb3cad84a48c7d5eccd27228fa9c34c0463",
}


def cone(small):
    """At high m the run used only the original quadratic-mode cone."""
    s = read("eighth_cone.cpp")
    if not small:
        return s

    def sub(a, b):
        nonlocal s
        if s.count(a) != 1:
            raise ValueError(a)
        s = s.replace(a, b)

    sub("r.lo()>.6 || p.lo()>.06", "r.lo()>.105 || p.lo()>.025")
    sub("I W=centered(u,c,2)", "I W=logRatio(l/c.L0)")
    sub(
        "I U=-W-centered(u,c,4);",
        "I U=c.m.hi()>.46?3*logRatio(g/c.m)+W:-W-logRatio(j/c.J0);",
    )
    s = (
        s[: s.index("    if(M.hi()>.5199999")]
        + "    if(M.hi()>.0599999)return false;\n"
        + s[s.index("    U=-M*c.z;") :]
    )
    sub(
        "if(P.hi()>Px || E.mag()>Ex || R.hi()>Rx)",
        "if(P.hi()>.080999 || E.mag()>.312499 || R.hi()>1.049999)",
    )
    sub("delta-(upw+1.e-8)*c.z*M", "delta-I(73)/100*c.z*M")
    sub("delta+(lw+1.e-8)*c.z*M", "delta+I(12)/100*c.z*M")
    sub(
        "A=I(A0-1.e-7)-Ac*root(I(M.hi()))-Ar*(1+R)",
        "A=I(121)/100-I(45)/100*(root(I(M.hi()))+1+R)",
    )
    sub("(v*(K-1.e-8))", "(v*4/5)")
    sub("(v*v*(C*C-1.e-8))", "(v*v*I(54)*54/10000)")
    return s


def source(case):
    parent = 5 if case in (0, 1, 6) else 0
    with TemporaryDirectory() as folder:
        s = volume_cut.source(parent, Path(folder))
    if sha256(s.encode()).hexdigest() != PARENT[parent]:
        raise ValueError("Parent changed")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if case == 8:
        s = source(7)
        sub("else if(c.d.hi()<.4799999)", "else if(c.d.hi()<.4999998)")
        return s
    if case == 7:
        s = source(5)
        sub(
            "else if(c.d.hi()<.4999999)",
            """else if(c.d.hi()<.4799999){Mx=.359999;Px=.779999;Ex=.749999;Rx=1.099999;K=.94;C=.96;A0=2.08;Ac=1.11;Ar=.21;upw=1.;lw=.31;}
    else if(c.d.hi()<.4999999)""",
        )
        sub("++restarts > 200000", "++restarts > 400000")
        return s
    if case == 6:
        s = source(1)
        sub(".026495933532714844", ".035455092787742615")
        sub("double l = .4375, r = .5;", "double l = .40625, r = .5;")
        sub("(2.25*P-2*m*(1-m)).lo()>0", "(m.lo()>.4375 && (2.25*P-2*m*(1-m)).hi()<0)")
        sub("(V - 7 * z).hi() < 0", "(V - 8 * z).hi() < 0")
        sub("++restarts > 320000", "++restarts > 450000")
        return s
    if parent == 5:
        sub(
            "(V - 6 * z).hi() < 0 || (V - 7 * z).lo() > 0",
            "(V - 7 * z).hi() < 0 || (V - %d * z).lo() > 0" % (8 + case),
        )
        sub(
            "I r4=root(root(t)),r=r4*root(root(r4))*root(root(root(r4)));",
            "I r=root(root(t)),q=t.lo()>=.0625?r:r*root(root(r));",
        )
        sub(
            "I rt = root(t);\n      if ((V",
            """if((2*(1-G*q)*(P-G*q*q*q)-D*q*q*q).hi()<0){++cut;return true;}
      I rt = root(t);
      if ((V""",
        )
        sub("P.hi() < .19", "P.hi() < .11")
        sub(
            "(2.25 * P - 2 * m * (1 - m)).hi() < 0",
            "(4 * P - 2 * m * (1 - m)).hi() < 0 || "
            + (
                "(m.lo()>.4375 && (2.25*P-2*m*(1-m)).hi()<0)"
                if case == 0
                else "(2.25*P-2*m*(1-m)).lo()>0"
            ),
        )
        sub("i > 15 || j < 0", "i > 23 || j < 0")
        sub("t.lo() > .09375", "t.lo() > .125")
        sub("> .01171875", "> .015625")
        sub(
            "++restarts > 240000",
            "++restarts > 360000" if case == 0 else "++restarts > 320000",
        )
        if case == 1:
            sub("K.lo() > .043896", "K.lo() > .026495933532714844")
            sub("double l = .3359375, r = .5;", "double l = .4375, r = .5;")
            sub("t.hi() < .015625", "t.hi() < .0078125")
            sub(
                "I V = -logarithm(t), z = 3 * m - 1;",
                "I V = -logarithm(t), z = 3 * m - 1;\n      ",
            )
            sub("(G * G * P).hi() < .00077", "(G * G * P).hi() < .0006")
        return s

    sub(
        "(V-6*z).hi()<0 || (V-7*z).lo()>0",
        "t.hi()<.125 || t.lo()>.625 || "
        + ("(V-8*z).hi()<0" if case == 5 else "(V-7*z).hi()<0 || (V-8*z).lo()>0"),
    )
    sub("(n<112?32:24)", "39" if case == 5 else "32")
    sub("I r4=root(rt),r=r4*root(root(r4))*root(root(root(r4)));", "I r=root(rt);")
    sub("I b=r*root(root(root(root(r4))));", "I b=r;")
    sub("++restarts > 180000", "++restarts > 200000")
    sub("struct Test {", cone(case == 2) + "struct Test {")
    sub(
        "if (slowCut(u, c, outer) || cone(u, c))",
        "if (beforeTurn(u,c) || slowCut(u, c, outer) || cone(u, c))",
    )
    sub("constexpr double tilt = 0.;", "double tilt=0.,mref=0.;")
    sub("tilt * (a.m - 7. / 16)", "tilt * (a.m-mref)")
    sub("I X = sh.eval(a), t = a.t,", "I X = sh.eval(a), t = actual(a),")
    sub("abs(beta) < 100", "abs(beta) < 400")
    sub("z.x>.085", "z.x>.04")
    sub("t.r * scale", "a.t.r * scale")
    sub("if (n < 85 || n >= 128", "if (n < 368 || n >= 444")
    a = s.index("  I m = n == 85")
    b = s.index("  Test sol;", a)
    s = (
        s[:a]
        + """  I m((n+.5)/1024,1./2048);
  I v((j-100+.5)/32,1./64);
  mref=m.x;
  tilt=-(n<376?13:n<384?11:n<392?9:n<400?8:n<412?6:n<420?5:n<432?4:3);
"""
        + s[b:]
    )
    sub("sol.last = n >= 117;", "sol.last=false;")
    sub(
        "    Shear keep = sh;",
        """    double mx=max(a.X.r,max(a.t.r*2,a.m.r*6));
        if((prefer==2&&a.m.r*320<mx)||(prefer==1&&a.t.r*80<mx)||(prefer==0&&a.X.r*40<mx)||prefer==-1)
        prefer=(a.X.r==mx ? 0 : a.t.r*2==mx ? 1 : 2);
    Shear keep = sh;""",
    )
    if case != 4:
        return s

    # Exchange the shear of X for a shear of t, with both tangent slots active.
    sub("  I slope;", "  I slope,slope2;")
    sub("slope * a[0][i] + a[1][i]", "slope * a[0][i] + slope2 * a[1][i]")
    sub("u.w[0] + abs(a[1])", "u.w[0] + abs(a[1])*u.w[1]")
    sub("u.w[0] + abs(b)", "u.w[0] + abs(b)*u.w[1]")
    sub(
        """  X=sh.eval(in);
  I t = actual(in);""",
        """  I t = sh.eval(in);""",
    )
    sub("I X = sh.eval(a), t = actual(a)", "I X = a.X, t = sh.eval(a)")
    sub(
        "u.slope=X*(chi+logarithm(k/X)/V)/t-sh.a;",
        "u.slope=X*(chi+logarithm(k/X)/V)/t; u.slope2=1-sh.a*u.slope;",
    )
    sub("u.w = {u.slope.mag(), 1., 0.};", "u.w={u.slope.mag(),u.slope2.mag(),0.};")
    sub("power(u, X, k, 1, sh.a, sh.b)", "power(u, X, k, 1, 0, 0)")
    sub("power(u, t, k, 0, 1, tilt)", "power(u, t, k, sh.a, 1, sh.b)")
    first = s.index("struct Shear {")
    last = s.index("T power(", first)
    s = (
        s[:first]
        + """
double tilt=0.,mref=0.;
struct Shear {
  double a=0,b=0,x0=0,m0=0;
  I eval(Input x) const {
    I t=I(x.t.x)+a*(I(x.X.x)-x0)+b*(I(x.m.x)-m0);
    assert(t.r<0x1p-46);
    return I(t.x,wide(t.r+x.t.r+abs(a)*x.X.r+abs(b)*x.m.r));
  }
};
"""
        + s[last:]
    )
    sub("sol.sh = {};", "sol.sh = {0.,tilt,0.,mref};")
    a = s.index("    int id = 1;")
    b = s.index("    for (int j = 0; j < 3; j++)", a)
    s = (
        s[:a]
        + """    int id=0;
    for(int i=1;i<5;i++)
      if(abs(u.a[1][i])>abs(u.a[1][id]))id=i;
    if(abs(u.a[1][id])>.0001){
      alpha=-u.a[0][id]/u.a[1][id];
      beta=-u.a[2][id]/u.a[1][id];
    }else alpha=beta=0;
"""
        + s[b:]
    )
    a = s.index("    if (!sh.a && !sh.b")
    b = s.index("    Shear keep = sh;", a)
    s = (
        s[:a]
        + """    if(sh.x0==0 && dist*std::sqrt(z.x)>2.65 && abs(alpha)<12 && abs(beta)<30 &&
        a.X.r<.016 && a.t.r<.008){
       double B=tilt+beta;
       I diff=I(B)-tilt;
       I c=I(a.t.x)+tilt*(I(a.m.x)-mref);
       I need=I(a.t.r)+c.r+I(abs(alpha))*a.X.r+I(diff.mag())*a.m.r;
       if(need.hi()<3.95*a.t.r && need.lo()>1.08*a.t.r){
         a.t.x=c.x;
         while(a.t.r<need.hi())a.t.r*=2;
         sh={alpha,B,a.X.x,a.m.x};
         prefer=1;
       }
    }
    double mx=max(a.X.r,max(a.t.r*2,a.m.r*6));
    if((prefer==2&&a.m.r*320<mx)||(prefer==1&&a.t.r*128<mx)||(prefer==0&&a.X.r*40<mx)||prefer==-1)
        prefer=(a.X.r==mx ? 0 : a.t.r*2==mx ? 1 : 2);
"""
        + s[b:]
    )
    return s


# The alternative volume shear is used only on these (m, S) bins.
VOLUME = {
    (381, 112),
    (382, 112),
    (385, 111),
    (389, 110),
    (393, 109),
    (394, 109),
    (390, 110),
    (388, 110),
    (386, 111),
    (384, 111),
    (392, 109),
    (395, 109),
    (383, 112),
    (380, 112),
    (391, 110),
    (387, 111),
    (387, 110),
}
START = 376
STOP = 431
REMAINDER = {
    (2, 9, 2),
    (2, 10, 2),
    (2, 11, 2),
    (2, 12, 2),
    (3, 7, 2),
    (3, 8, 2),
    (3, 9, 2),
    (3, 10, 2),
    (4, 7, 1),
    (5, 6, 1),
}


def candidates():
    """Necessary inequalities over 96 closed angular panels, in rationals."""

    def exp_bounds(x):
        assert 0 <= x < 5
        a = sum(x**i / factorial(i) for i in range(32))
        return a, a + x**32 / factorial(32) / (1 - x / 33)

    boxes = set()
    for n in range(416, 512):
        L, R = Q(n, 1024), Q(n + 1, 1024)
        A = 2 * L**3 * (1 - L)
        B = 2 * R**3 * (1 - R)
        low = A / exp_bounds(9 * (3 * R - 1))[1]
        upper = min(B / 8, B / exp_bounds(8 * (3 * L - 1))[0])
        Kl = 8 * R**3 * (1 - R) ** 2 * (1 - 2 * R)
        Ku = 8 * L**3 * (1 - L) ** 2 * (1 - 2 * L)
        if low > upper:
            continue
        for a in range(22):
            p = max(Q(a, 8), L * (1 - L) / 2)
            q = Q(a + 1, 8)
            if L >= Q(7, 16):
                p = max(p, Q(8, 9) * L * (1 - L))
            if p > q:
                continue
            for i in range(24):
                if (i + 1) ** 2 * q < 4096 * low or i * i * p > 4096 * upper:
                    continue
                for j in range(16):
                    if 2 * (i + 1) * (j + 1) * q < 512 * Kl or 2 * i * j * p > 512 * Ku:
                        continue
                    if (
                        4 * (j + 1) ** 2 * q * upper < 64 * Kl**2
                        or 4 * j * j * p * low > 64 * Ku**2
                    ):
                        continue
                    boxes.add((a, i, j))
    return boxes


def tiles():
    for n, i, j in product(range(22), range(24), range(24)):
        yield 0, n, i, j
    for n, i, j in product(range(2), range(4, 24), range(24)):
        yield 1, n, i, j
    for n, j in product(range(START, 444), range(103, 121)):
        high = n >= 412 or (407 <= n <= 411 and j in (106, 107))
        part = 2 if high else 4 if (n, j) in VOLUME else 3
        yield part, 1, j, n
    for n, j in product(range(368, STOP), range(103, 121)):
        incoming = 401 <= n <= 418 and (n, j) != (401, 107)
        half = 419 <= n <= 421 and (n, j) != (421, 104)
        yield 7 if incoming else 8 if half else 5, 1, j, n
    for n, i, j in sorted(candidates() - REMAINDER):
        yield 6, n, i, j


def record(key, output):
    # Preserve the checked executable arguments and normalize the two formats.
    part, *args = key
    v = volume_cut.record((5 if part in (0, 1, 6) else 0, *args), output)
    return " ".join([str(part), *v.split()[1:]])


def audit(lines, parts=range(len(LABELS))):
    expected = {k for k in tiles() if k[0] in parts}
    total = {i: Counter() for i in parts}
    depths = {i: 0 for i in parts}
    for row in lines:
        data = tuple(map(int, row.split()))
        key = data[:4]
        if len(data) != 11 or key not in expected or min(data[4:]) < 0:
            raise ValueError(row)
        expected.remove(key)
        i = key[0]
        cells, germs, steps, good, drops, cuts, depth = data[4:]
        roots = 1 if i in (0, 1, 6) else 33 if i in (5, 7, 8) else 26
        if (
            cells < roots
            or cells != 2 * (good + drops + cuts) - roots
            or not good + drops <= germs <= cells - cuts
            or i not in (0, 1, 6)
            and cells != germs + cuts
            or depth > (55 if i in (0, 1, 6) else 61)
        ):
            raise ValueError(row)
        depths[i] = max(depths[i], depth)
        total[i].update(
            tiles=1,
            cells=cells,
            attempts=germs,
            steps=steps,
            transverse=good,
            excluded=drops,
            cuts=cuts,
        )
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    for i, counts in total.items():
        print("PASS", LABELS[i], dict(counts), "depth", depths[i])
    print("Total", dict(sum(total.values(), Counter())))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--part", choices=LABELS)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    mode.add_argument(
        "--retry",
        nargs=3,
        metavar=("N", "I", "J"),
        type=int,
        help="Try one open late box without changing the certified grid.",
    )
    args = p.parse_args()
    if args.retry:
        if args.part or tuple(args.retry) not in REMAINDER:
            p.error("Use --retry N I J alone with a triple from REMAINDER")
        args.part = "late"
    parts = [LABELS.index(args.part)] if args.part else range(len(LABELS))
    if args.audit:
        print("Tile counts only, no integrations")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-eighth-") as d:
        root = Path(d)
        if args.source:
            args.source.mkdir()
        for i in parts:
            src = (args.source or root) / (LABELS[i] + ".cpp")
            src.write_text(source(i))
            if not args.source:
                compile_cpp(src, root / LABELS[i])
        if args.source:
            return

        def check(key):
            binary = root / LABELS[key[0]]
            proc = run([binary, *map(str, key[1:])], text=True, stdout=-1)
            if proc.returncode:
                raise RuntimeError(f"Failed {key}\n{proc.stdout}")
            return record(key, proc.stdout)

        if args.retry:
            # Preserve a nonzero solver exit on inconclusive trials.
            trial = run([root / "late", *map(str, args.retry)])
            raise SystemExit(trial.returncode)

        keys = [key for key in tiles() if key[0] in parts]

        def priority(k):
            i, n, j, m = k
            if i in (0, 1, 6):
                return (1, abs(m - 2))
            target = 7.9 if i not in (5, 7, 8) else 8.3
            # Cost heuristic only.
            from math import log

            v = -log((j - 99.5) / 32)
            return (0, abs(v / (3 * (m + 0.5) / 1024 - 1) - target))

        order = sorted(keys, key=priority)
        with ThreadPoolExecutor(args.jobs) as pool:
            outputs = dict(zip(order, pool.map(check, order)))
        lines = [outputs[k] for k in keys]
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
