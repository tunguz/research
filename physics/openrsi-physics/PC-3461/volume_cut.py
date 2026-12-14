"""Regenerate and replay the projected volume tests from VOLUME_CUT.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import deep_flow
import negative_jets
from middle_flow import compile_cpp
from tube import read

LABELS = (
    "band",
    "directions",
    "positive",
    "scalar",
    "negative",
    "axis",
    "jets",
    "positive-bridge",
    "negative-bridge",
    "small-E",
    "thin-scalar",
    "thin-flow",
    "bridge-scalar",
    "positive-split",
    "negative-split",
)


def source(case, folder):
    if case in (0, 1):
        s = deep_flow.source(0)
    elif case in (2, 7, 13):
        s = deep_flow.source(4)
    elif case in (3, 6, 10, 12):
        s = negative_jets.scalar(folder)
    elif case in (4, 8, 9, 11, 14):
        s = negative_jets.outer()
    elif case == 5:
        s = deep_flow.source(3)
    else:
        raise ValueError(case)
    hashes = (
        "89fba2b85626a3b67430845e74e954938290849f1df20e7e7e41a52f0a40174a",
        "89fba2b85626a3b67430845e74e954938290849f1df20e7e7e41a52f0a40174a",
        "059fbc7f9c27864dbedee7ebf70579e758996a27570df7d54cec71446824bc43",
        "2c6585d0dc315bae9fcceec8d5a1c6cda683a125a11c60c773df90142b2b3957",
        "97a52d7b708b522034da0d0024a66e6218fe86a4650e8cf152abd5cca3093a9a",
        "b48cf000ce33498157679e37af57ca8d2867456ad111fb1973810ede5a1973b3",
        "2c6585d0dc315bae9fcceec8d5a1c6cda683a125a11c60c773df90142b2b3957",
    )
    if (
        sha256(s.encode()).hexdigest()
        != hashes[(0, 1, 2, 3, 4, 5, 6, 2, 4, 4, 3, 4, 3, 2, 4)[case]]
    ):
        raise RuntimeError("Parent calculation changed")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if case == 6:
        sub("double limit=.125;", "double limit=1.;")
        sub("count > 500000", "count > 1000000")
        return (
            s[: s.index("    if(t.lo()>.125")]
            + """
    if(D.hi()<4. && (4*A*P*D*D).hi()<.5){++charts; return true;}
"""
            + s[s.index("    if (P.r <= .25") :]
        )
    if case in (3, 10, 12):
        sub("if(t.lo()>.125)", "if(t.lo()>.125 || t.hi()<0x1p-20)")
        sub(
            "double v=min(.125,t.hi());\n    I r=root(root(I(v))),w=root(r),alpha=r*w;",
            """double v=min(.125,t.hi()),d=max(0x1p-20,t.lo());
    I r=root(root(I(v))),w=root(root(root(root(I(d))))),alpha=r*root(root(r));""",
        )
        sub("A-g*g*g*w)-D*g*g*w", "A*w-g*g*g)-D*g*g")
        sub(
            "g.lo()>.375 && P.hi()<.125 && D.hi()<.5 && K.hi()<.03",
            "g.lo()>.25 && P.hi()<.25 && D.hi()<1.",
        )

        if case == 12:
            s = s.replace("0x1p-20", ".0625")
            sub(
                "w=root(root(root(root(I(d))))),alpha=r*root(root(r))",
                "w=root(root(I(d))),alpha=r",
            )
            sub(
                "g.lo()>.25 && P.hi()<.25 && D.hi()<1.",
                "g.lo()>.125 && P.hi()<.5 && D.hi()<2.",
            )
        if case == 10:
            sub(
                "g.lo()>.25 && P.hi()<.25 && D.hi()<1.",
                "g.lo()>.125 && P.hi()<.25 && D.hi()<2.",
            )
            s = s.replace("0x1p-20", "0x1p-48")
        return s
    if case in (4, 8, 9, 11, 14):
        sub("I Cc(-.4375, .0625);", "I Cc(-.328125,.015625);")
        sub("I(min(.125, t.hi()))", "I(min(.0625, t.hi()))")
        sub("G.hi() < .375", "G.hi() < .25")
        sub("K.lo() > .03 || P.lo() > .125 ||", "K.lo() > .043896 || P.lo() > .25 ||")
        sub("(J * G).lo() > 1", "(J * G).lo() > 2")
        sub("double l = .40625, r = .5;", "double l=.3359375,r=.5;")
        sub("if (t.lo() > .125)", "if (t.lo() > .0625 || t.hi()<0x1p-20)")
        sub(
            """      double upper = min(.125, t.hi());
      I a1 = root(root(I(upper))), w = root(a1), alpha = w * a1;
      if ((2 * (1 - G * alpha) * (A - G * G * G * w) - J * G * G * G * .5 * w)""",
            """      double upper=min(.0625,t.hi()), lower=max(0x1p-20,t.lo());
      I r=root(root(I(upper))),w=root(root(root(root(I(lower))))),alpha=r*root(root(r));
      if ((2*(1-G*alpha)*(A*w-G*G*G)-J*G*G*G*.5)""",
        )
        sub(
            """      I alpha = root(t);
      if ((2 * (1 - G * alpha) * (A - G * G * G * alpha) -
           J * G * G * G * .5 * alpha)""",
            """      I r4=root(root(t)),w=root(root(root(r4))),alpha=r4*w*w*w;
      if ((2 * (1 - G * alpha) * (A - G * G * G * w) -
           J * G * G * G * .5 * w)""",
        )
        sub("-logarithm(t) - 6 *", "-logarithm(t) - 7 *")
        sub(
            "n < 6 || n > 15 || i < -30 || i > 0", "n < 4 || n > 15 || i < -25 || i > 2"
        )
        sub("i == -30 ? I(d, d) : I(1.5 * d, .5 * d)", "I(1.5*d,.5*d)")

        if case != 4:
            first = s.index("bool cone(const Box &u")
            last = s.index("  auto [dr, Gt", first)
            s = s[:first] + "\n" + read("volume_w.cpp") + s[last:]
        if case in (8, 14):
            sub("I(min(.0625, t.hi()))", "I(min(.125, t.hi()))")
            sub("t.lo() > .0625 || t.hi()<0x1p-20", "t.lo() > .125 || t.hi()<.0625")
            sub(
                "upper=min(.0625,t.hi()), lower=max(0x1p-20,t.lo())",
                "upper=min(.125,t.hi()), lower=max(.0625,t.lo())",
            )
            sub("I Cc(-.328125,.015625);", "I Cc(-.296875,.046875);")
            sub(
                "w=root(root(root(root(I(lower))))),alpha=r*root(root(r))",
                "w=root(root(I(lower))),alpha=r",
            )
            sub("P.lo() > .25 ||", "P.lo() > .5 ||")
        if case in (8, 11, 14):
            sub("G.hi() < .25", "G.hi() < .125")
            sub("(J * G).lo() > 2", "(J * G).lo() > 4")
            sub(
                "n < 4 || n > 15 || i < -25 || i > 2",
                "n < 2 || n > 15 || i < -25 || i > 4",
            )
        if case == 14:
            sub(
                "n < 2 || n > 15 || i < -25 || i > 4 || j < 0 || j >= 4",
                "n < 40 || n > 47 || i < 0 || i > 7 || j < 0 || j >= 4",
            )
            sub("double d = std::ldexp(1., i);", "double d=.25;")
            sub(
                "I((n + .5) / 16, 1. / 32), I((j + .5) * d * .5, d * .25)",
                "I((n+.5)/128,1./256), I((j + .5) * d * .5, d * .25)",
            )
            sub("I(1.5*d,.5*d)", "I(1+(i+.5)/8,1./16)")
        if case == 11:
            sub("I(1.5*d,.5*d)", "i == -25 ? I(d,d) : I(1.5*d,.5*d)")
            s = s.replace("0x1p-20", "0x1p-48")
            sub("t.lo() > .0625 || t.hi()", "t.lo() > 0x1p-20 || t.hi()")
            sub("upper=min(.0625,t.hi())", "upper=min(0x1p-20,t.hi())")
        return s
    # Only the first two charts have m as the third independent variable.
    # In the P,g,D chart the test uses L - L0(m) evaluated by intervals.
    code = read("volume_cut.cpp")
    declaration = "I clampI(I,double,double);"
    if case in (2, 5, 7, 13):
        declaration = """I clampI(I a,double lo,double hi) {
 lo=max(lo,a.lo()); hi=min(hi,a.hi());
 if(lo>hi)throw Drop{};
 return I(lo)+I(.5,.5)*(I(hi)-lo);
}"""
        code = code.replace("viaPressure(u,2,p,2)-(2-2*I(c.m.x))", "l-c.L0")
    begin = s.index("bool cone(const Box &u")
    end = s.index("  I Gt = (", begin)
    s = s[:begin] + "\n" + declaration + "\n" + code + s[end:]
    if case in (2, 5, 7, 13):
        sub(
            "I U = 3*logRatio(G/c.m)+logRatio(l/c.L0);",
            "I U = 3*logRatio(G/c.m)+logRatio(l/c.L0); U=clampI(U,U.lo(),0);",
        )
        if case == 5:
            sub("++restarts > 27000", "++restarts > 240000")
            sub("P.hi() < .11", "P.hi() < .19")
            sub(
                "(4 * P - 2 * m * (1 - m)).hi() < 0",
                "(2.25 * P - 2 * m * (1 - m)).hi() < 0",
            )
            sub("(V - 5 * z).hi() < 0", "(V - 6 * z).hi() < 0 || (V - 7 * z).lo() > 0")
            sub(
                "I r4 = root(root(t)), r = r4 * root(r4);",
                "I r4=root(root(t)),r=r4*root(root(r4))*root(root(root(r4)));",
            )
            sub(
                """((V - 6 * z).lo() > 0 &&
           ((r - G).hi() < 0 ||
            (2 * (r - G) * (P * r * r * r - G) - D * r).hi() < 0))""",
                "((r-G).lo()>0&&(2*(r-G)*(P*r*r*r-G)-D*r).lo()>0)",
            )
            sub("> .0078125", "> .01171875")
            sub("t.lo() > .0625 || t.hi()", "t.lo() > .09375 || t.hi()")
            return s
        sub("r=r4*root(root(r4))*root(root(root(r4)));", "r=r4;")
        sub("t.lo() > .125 || t.hi()", "t.lo() > .0625 || t.hi()")
        sub("(V - 6 * z).hi()", "(V - 7 * z).hi()")
        sub("++restarts > 140000", "++restarts > 420000")
        if case == 13:
            sub(
                "n < 0 || n > 21 || i < 0 || i > 15 || j < 0 || j >= 24",
                "n < 72 || n > 83 || i < 0 || i > 3 || j < 0 || j >= 1",
            )
            sub("double d = 1. / 64;", "double d = 1. / 256;")
            sub("I((n + .5) / 8, 1. / 16), I(d", "I((n + .5) / 32, 1. / 64), I(d")
            sub(
                "if (t.lo() > 0x1p-18",
                """if(P.lo()>0 && G.lo()>0){
      I ratio=root(root(P*P*P*P*P*P*P*G*G/(A*A*A)));
      I h=root(root(G*G*A/P));
      if((2*G*(1-h)*(ratio-1)-D).hi()<0){++cut;return true;}
    }
    if (t.lo() > 0x1p-18""",
            )
        if case == 7:
            sub(
                "t.lo() > .0625 || t.hi() < .0000152587890625",
                "t.lo() > .125 || t.hi() < .0625",
            )
            sub("if (t.lo() > 0x1p-18", "if (t.lo() > .0078125")
            sub("(G * G * P).hi() < .00000075", "(G * G * P).hi() < .003")
        return s

    sub(
        """    I U = c.m.hi()>.47 ? 3*logRatio(G/c.m)+logRatio(l/c.L0) : -centered(u,c,2)-centered(u,c,4);
    I W = centered(u,c,2);""",
        """    I W = logRatio(1+impose(Lw,viaPressure(u,2,p,2)-(2-2*I(c.m.x)))/c.L0);
    I U = c.m.hi()>.47 ? 3*logRatio(G/c.m)+W : -W-logRatio(1+(viaPressure(u,4,p,4)-(2-4*I(c.m.x)))/c.J0);
    U=clampI(U,U.lo(),0);""",
    )
    sub("side ? 7", "side ? 9")
    sub("side ? 102", "side ? 100")
    sub("  Test sol;", "  if(j==100) v=I(3./128,1./128);\n  Test sol;")
    sub("++restarts > 130000", "++restarts > 180000")
    sub(
        "i = 6; i < (n<120?86:32)",
        "i = 6; i < (n<112?32:24)" if case == 0 else "i = 6; i < 70",
    )
    sub(
        "(V-5*z).hi()<0",
        "(V-6*z).hi()<0 || (V-7*z).lo()>0" if case == 0 else "(V-7*z).hi()<0",
    )
    core = """      I r4=root(rt),r=r4*root(root(r4))*root(root(root(r4)));
      I b=r*root(root(root(root(r4))));
      if((2*(1-g*b)*(P-g*b*b*b)-D*b*b*b).hi()<0 ||
         ((r-g).lo()>0&&(2*(r-g)*(P*r*r*r-g)-D*r).lo()>0)){
        ++cut;return true;
      }
"""
    if case == 1:
        core = (
            """      I R=root(rt);
      if(((R-g).hi()<0 || (2*(R-g)*(P*R*R*R-g)-D*R).hi()<0) && (2*(1-g*R)*(P-g*R*R*R)-D*R*R*R).lo()>0){++cut;return true;}
"""
            + core
        )
    sub(
        """      if((V-6*z).lo()>0){
        I r4=root(rt),r=root(r4)*r4;
        if((r-g).hi()<0 || (2*(r-g)*(P*r*r*r-g)-D*r).hi()<0){++cut;return true;}
      }""",
        core,
    )
    sub(
        """        while (a.X.r < X.r + w)
          a.X.r *= 2;""",
        """        I need=I(a.X.r)+I(abs(alpha))*a.t.r+I(abs(beta))*a.m.r;
        while (a.X.r < X.r + w)
          a.X.r *= 2;
        assert(a.X.r>=need.hi());""",
    )
    return s


def tiles():
    for case, stop, j0 in [(0, 128, 103), (1, 120, 104)]:
        for n in range(87, stop):
            for j in [10, 11, *range(j0, 124)]:
                yield case, 1, j, n
    for n in range(3, 22):
        for i in range(12):
            for j in range(10):
                if n not in (18, 19, 20) or i or j:
                    yield 2, n, i, j
    for n in range(16):
        yield 3, 1, n
    for n in range(4, 16):
        for i in range(-8, 3):
            for j in range(4):
                yield 4, n, i, j
    for n in range(22):
        for i in range(16):
            for j in range(24):
                yield 5, n, i, j
    for n in range(16):
        yield 6, 1, n
    for n in range(3, 22):
        for i in range(12):
            for j in range(10):
                yield 7, n, i, j
    for n in range(2, 10):
        for i in range(-9, 5):
            for j in range(4):
                if (n, i, j) != (5, 0, 0):
                    yield 8, n, i, j
    for n in range(4, 10):
        for i in range(-23, -8):
            for j in range(4):
                yield 9, n, i, j
    for n in range(16):
        yield 10, 1, n
    for n in range(2, 12):
        for i in range(-25, 5):
            for j in range(4):
                yield 11, n, i, j
    for n in range(16):
        yield 12, 1, n
    for n in range(72, 84):
        for i in range(4):
            yield 13, n, i, 0
    for n in range(40, 48):
        for i in range(8):
            for j in range(4):
                yield 14, n, i, j


def record(key, output):
    if key[0] < 2:
        return deep_flow.record(key, output)
    row = output.split()
    if len(row) != len(key) + 7 or row[:-7] != ["PASS", *map(str, key[1:])]:
        raise ValueError(output)
    return " ".join(map(str, (*key, *map(int, row[-7:]))))


def audit(lines, parts=range(len(LABELS))):
    expected = {key for key in tiles() if key[0] in parts}
    counts = {c: Counter() for c in parts}
    maximum = {c: 0 for c in parts}
    for line in lines:
        data = tuple(map(int, line.split()))
        key = data[:-7]
        if key not in expected or min(data[-7:]) < 0:
            raise ValueError(line)
        expected.remove(key)
        case = key[0]
        nodes, germs, steps, kept, drops, cuts, depth = data[-7:]
        roots = (26 if key[-1] < 112 else 18) if case == 0 else 64 if case == 1 else 1
        if (
            nodes < roots
            or nodes != 2 * (kept + drops + cuts) - roots
            or depth
            > [61, 61, 55, 57, 91, 55, 57, 55, 91, 91, 57, 91, 57, 55, 91][case]
            or not drops + (kept if case not in (3, 6, 10, 12) else 0)
            <= germs
            <= nodes - cuts
            or case < 2
            and nodes != germs + cuts
        ):
            raise ValueError(line)
        counts[case].update(
            tiles=1,
            nodes=nodes,
            attempts=germs,
            steps=steps,
            kept=kept,
            drops=drops,
            cuts=cuts,
        )
        maximum[case] = max(maximum[case], depth)
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    for c in counts:
        print("PASS", LABELS[c], dict(counts[c]), "max depth", maximum[c])
    print("Total", dict(sum(counts.values(), Counter())))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--part", choices=LABELS)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--record", type=Path)
    mode.add_argument("--source", type=Path)
    mode.add_argument("--audit", type=Path)
    args = parser.parse_args()
    parts = [LABELS.index(args.part)] if args.part else range(len(LABELS))
    if args.audit:
        print("Tile counts only, no integrations")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-volume-") as temp:
        folder = Path(temp)
        if args.source:
            args.source.mkdir()
        binaries = {}
        for c in parts:
            src = (args.source or folder) / (LABELS[c] + ".cpp")
            src.write_text(source(c, folder))
            if not args.source:
                binaries[c] = src.with_suffix("")
                compile_cpp(src, binaries[c])
        if args.source:
            return

        def check(key):
            output = run([binaries[key[0]], *map(str, key[1:])], text=True, stdout=-1)
            if output.returncode:
                raise RuntimeError(
                    f"Unresolved {key} (exit {output.returncode})\n{output.stdout}"
                )
            return record(key, output.stdout)

        keys = [k for k in tiles() if k[0] in parts]
        # Prioritize costly regions without relying on saved output.
        order = sorted(
            keys,
            key=lambda k: (
                k[0] in (2, 4) and k[-1] != 0,
                k[0] in (0, 1) and k[2] > 110,
                -k[-1] if k[0] in (0, 1) else k[0],
            ),
        )
        with ThreadPoolExecutor(args.jobs) as pool:
            results = dict(zip(order, pool.map(check, order)))
        lines = [results[k] for k in keys]
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
