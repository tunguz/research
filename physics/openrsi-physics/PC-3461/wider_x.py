"""Large-X test through 9z in WIDER_X.md (Clang C++20)."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import large_x
import volume_cut


def margins():
    x = Q(9, 2)
    assert (
        sum(x**n / factorial(n) for n in range(24))
        + x**24 / factorial(24) / (1 - x / 25)
        < 100
    )
    assert large_x.exp_bounds(Q(2, 3))[1] < 2
    assert Q(1, 6) + Q(5, 16) == Q(23, 48)
    assert Q(2, 3) * Q(48, 23) > Q(9, 8)
    assert Q(32, 9) ** 23 < 2**48
    assert Q(1, 6) - Q(2, 3) / x < Q(1, 32)
    assert Q("-.140625") - Q(".171875") == -Q(5, 16)
    assert Q("-.140625") + Q(".171875") == Q(1, 32)
    assert Q(1, 100) > Q(81, 2**32) > Q(1, 2**48)
    assert Q(1, 100) > Q(1, 128)
    assert Q(32, 729) < Q(".043896")
    m = Q(3, 8)
    assert 3 * m - 1 == Q(1, 8)
    assert 2 * m / 10 > Q(1, 16)
    assert 2 * m**3 * (1 - m) / 100 > Q(1, 2048)
    assert 4 * (1 - m) * (1 - 2 * m) * 100 < 80
    assert Q(1, 8) * 16 + 40 < 64
    # g in [3/16, 3/8] for the second chart.
    assert 2 * m**3 * (1 - m) / 100 > Q(".000625")
    assert Q(".000625") / m**2 > Q(1, 256)
    assert m * m / 8 == Q(".017578125")
    print("PASS exact margins")


def regular_solver():
    s = large_x.source("wide_cut")
    if (
        sha256(s.encode()).hexdigest()
        != "0fbe2bc0f2df6f3bdc58113fb1a0ec4a16b609b2779bda1359abdd1d33db79de"
    ):
        raise ValueError("Parent solver changed")

    def sub(a, b):
        nonlocal s
        if s.count(a) != 1:
            raise ValueError((s.count(a), a))
        s = s.replace(a, b)

    sub("I Cc(-.171875,.171875);", "I Cc(-.140625,.171875);")
    sub("G.hi()<.0625", "G.hi()<.03125")
    sub("J.lo()>40", "J.lo()>80")
    sub("P.hi()<.0009765625", "P.hi()<.00048828125")
    sub("t.hi()<.015625", "t.hi()<.0078125")
    sub("(V-6*z).hi()<0 || (V-7*z).lo()>0", "(V-8*z).hi()<0 || (V-9*z).lo()>0")
    ix = s.index("      I a1=root(root(t)),")
    jx = s.index("      try {", ix)
    s = (
        s[:ix]
        + """      I r=root(root(t));
      if (t.lo()<.0625) r=r*root(root(r));
      if ((2*(1-G*r)*(L-r*r*r) - .5*J*r*r*r).hi()<0){
        ++cut;return true;
      }
"""
        + s[jx:]
    )
    i = s.index("  if (n<", s.index("int main("))
    j = s.index("    return 1;", i)
    s = (
        s[:i]
        + """  if (n<1||n>7||i< -11||i>5||j<0||j>3)
    return 2;
  Test u;
  double d=std::ldexp(1.,i);
  if(!u.cover({I((n+.5)/16,1./32),I((j+.5)*d*.5,d*.25),I(1.5*d,.5*d)}))
"""
        + s[j:]
    )
    sub("++restarts > 600000", "++restarts > 50000")
    return s


def axis_solver():
    s = volume_cut.source(5, None)
    if (
        sha256(s.encode()).hexdigest()
        != "fe56c5413e5bf775d44af7885b1fadb3cad84a48c7d5eccd27228fa9c34c0463"
    ):
        raise ValueError("Parent chart changed")

    def sub(a, b):
        nonlocal s
        if s.count(a) != 1:
            raise ValueError((a, s.count(a)))
        s = s.replace(a, b)

    sub("P.hi() < .19 || P.lo() > 2.75", "P.hi() < .00390625 || P.lo() > .125")
    sub(
        "(G * G * P).lo() > .01171875 || (G * G * P).hi() < .00077",
        "(G * G * P).lo() > .017578125 || (G * G * P).hi() < .000625",
    )
    sub("double l = .3359375, r = .5;", "double l=.375,r=.5;")
    sub("t.lo() > .09375 || t.hi() < .015625", "t.lo() > .28125 || t.hi() < .0078125")
    sub("(2.25 * P - 2 * m * (1 - m)).hi() < 0", "(4*P-2*r*(1-r)).lo()>0")
    sub("P.lo() > .05", "P.lo() > .003")
    i = s.index("      I r4=root(root(t)),r=r4*")
    j = s.index("      if (test(a, Pars", i)
    s = (
        s[:i]
        + """      bool bridge=G.x>.3125;
      I threshold=G.x<.25?2:1;
      I ceiling=bridge?2:4;
      I q=root(root(t));
      if(t.lo()<.0625)q=q*root(root(q));
      if((V-(bridge?7:8)*z).hi()<0 || (V-9*z).lo()>0 ||
         (P+D-threshold*G).hi()<0 || (P+D-ceiling*G).lo()>0 ||
         ((6*G-4)*G*P+P*P+2*G*D).hi()<0 ||
         (2*(1-G*q)*(P-G*q*q*q)-D*q*q*q).hi()<0){
          ++cut;return true;
      }
"""
        + s[j:]
    )
    sub(
        "n < 0 || n > 21 || i < 0 || i > 15 || j < 0 || j >= 24",
        "n < 0 || n > 3 || i < 12 || i > 23 || j < 0 || j >= 10",
    )
    sub("I((n + .5) / 8, 1. / 16)", "I((n+.5)/32,1./64)")
    sub("++restarts > 240000", "++restarts > 90000")
    return s


def refined_solver():
    s = axis_solver()

    def sub(x, y):
        nonlocal s
        if s.count(x) != 1:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub("int iter=0;iter<2;iter++", "int iter=0;iter<3;iter++")
    sub("  for(int iter=0;", "  double limit=10;\n  for(int iter=0;")
    sub(
        "    p=clampI(p,0,((A*square(Lw)+2*square(h)/3)/den).hi());",
        """    I residual=A*square(Lw)+2*square(h)/3;
    limit=min(limit,(residual/(2*reconstruct({r,p,l,h,j})-j)).hi());
    p=clampI(p,0,(residual/den).hi());""",
    )
    sub("U=clampI(U,U.lo(),0);", "U=clampI(U,-limit,0);")
    sub(
        "n < 0 || n > 3 || i < 12 || i > 23 || j < 0 || j >= 10",
        "n<0 || n>15 || i<24 || i>47 || j<0 || j>=20",
    )
    sub("double d = 1. / 64;", "double d=1./128;")
    sub("I((n+.5)/32,1./64)", "I((n+.5)/128,1./256)")
    sub("I((j + .5) / 8, 1. / 16)", "I((j+.5)/16,1./32)")
    sub("++restarts > 90000", "++restarts > 250000")
    sub(
        "      if((V-(bridge?7:8)*z).hi()<0",
        """      I v=t.lo()<.0625?root(root(root(root(t)))):q;
      if((2*(1-G*q)*(A*v-G*G*G)-D*G*G).hi()<0 ||
         (V-(bridge?7:8)*z).hi()<0""",
    )
    sub("struct Test {", "struct Test {\n  I originalP;")
    sub("  Test u;", "  Test u;\n  u.originalP=I((n+.5)/128,1./256);")
    sub(
        "if (G.hi() <= 0 || P.hi() < .00390625",
        "if (P.hi()<originalP.lo() || P.lo()>originalP.hi() || G.hi() <= 0 || P.hi() < .00390625",
    )
    return s


REFINE = {
    (1, 20, 4),
    (3, 13, 4),
    (1, 16, 4),
    (1, 19, 4),
    (2, 13, 4),
    (2, 19, 4),
    (1, 22, 3),
    (2, 14, 4),
    (2, 20, 4),
    (3, 14, 4),
}
OMIT = {(3, 1, 0), (4, 0, 0), (4, 1, 0), (5, 0, 0)}
LAYERS = {3: (2, 4, 8), 4: (1, 4, 10), 5: (1, 2, 6)}


def source(part):
    if part == "refined":
        return refined_solver()
    return regular_solver() if part == "regular" else axis_solver()


def jobs(part):
    if part == "regular":
        return [
            (n, i, j)
            for n in range(1, 8)
            for i in range(-11, 6)
            for j in range(4)
            if (n, i, j) not in OMIT
        ]
    if part == "refined":
        return [
            (4 * a + u, 2 * b + v, 2 * k + w)
            for a, b, k in sorted(REFINE)
            for u in range(4)
            for v in range(2)
            for w in range(2)
        ]
    sectors = (5,) if part == "bridge" else (3, 4)
    return [
        (n, i, j)
        for k in sectors
        for n in range(4)
        for i in range(4 * k, 4 * k + 4)
        for j in range(LAYERS[k][2])
        if (n, i, j) not in REFINE
    ]


def grid_checks():
    regular = {(n, i, j) for n in range(1, 8) for i in range(-11, 6) for j in range(4)}
    basic = set(jobs("regular"))
    assert basic.isdisjoint(OMIT) and basic | OMIT == regular
    assert jobs("bridge") and OMIT == {(3, 1, 0), (4, 0, 0), (4, 1, 0), (5, 0, 0)}
    for k, i, j in OMIT:
        e0, e1, end = LAYERS[k]
        assert j == 0 and e0 <= 2**i and 2 ** (i + 1) <= e1
        assert Q(k + 1, 16) * e1 == Q(end, 8)
        assert Q(k, 16) == Q(4 * k, 64) and Q(k + 1, 16) == Q(4 * k + 4, 64)
    assert Q(4, 32) == Q(1, 8)
    bridge = set(jobs("bridge"))
    axis = set(jobs("axis"))
    assert bridge.isdisjoint(axis)
    assert (bridge | axis).isdisjoint(REFINE)
    refined = set(jobs("refined"))
    assert len(refined) == 16 * len(REFINE)
    assert {(a // 4, b // 2, k // 2) for a, b, k in refined} == REFINE
    assert Q(4, 128) == Q(1, 32) and Q(2, 128) == Q(1, 64) and Q(2, 16) == Q(1, 8)
    assert bridge | axis | REFINE == {
        (n, i, j)
        for i in range(12, 24)
        for n in range(4)
        for j in range(8 if i < 16 else 10 if i < 20 else 6)
    }
    assert (5, 0, 0) in OMIT and all(i >= 20 for _, i, _ in bridge)
    assert all(i < 20 for _, i, _ in axis)
    assert len(REFINE) == 10
    assert LAYERS == {3: (2, 4, 8), 4: (1, 4, 10), 5: (1, 2, 6)}
    print("PASS grids and chart change")


def audit(rows, parts):
    expected = {(part, *job) for part in parts for job in jobs(part)}
    totals = {part: [0] * 8 for part in parts}
    for row in rows:
        part, status, *values = row.split()
        *coords, nodes, germs, steps, transverse, drops, cuts, depth = map(int, values)
        key = (part, *coords)
        if status != "PASS" or key not in expected:
            raise ValueError(row)
        expected.remove(key)
        counts = (1, nodes, germs, steps, transverse, drops, cuts, depth)
        # The axis chart can subdivide before starting an integration
        # if a lower bound on P, g or t remains too small.
        if (
            min(counts) < 0
            or nodes != 2 * (transverse + drops + cuts) - 1
            or not transverse + drops <= germs <= nodes - cuts
            or part == "regular"
            and germs + cuts != nodes
            or depth > (91 if part == "regular" else 55)
        ):
            raise ValueError(row)
        for i in range(7):
            totals[part][i] += counts[i]
        totals[part][-1] = max(totals[part][-1], depth)
    if expected:
        raise ValueError("Incomplete grid")
    for part in parts:
        print("PASS", part, *totals[part])


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    choices = ["regular", "bridge", "axis", "refined"]
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--part", choices=choices)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    args = ap.parse_args()
    margins()
    grid_checks()
    parts = (args.part,) if args.part else choices
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-wider-x-") as tmp:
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
            return (part == "regular", abs(j - 3), abs(i - 17), 3 - n)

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
