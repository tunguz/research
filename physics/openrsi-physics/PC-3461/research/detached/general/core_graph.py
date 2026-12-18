"""Replay the polynomial band and slope localization of core_graph.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import interior_warp
from halfline_vertex import compile_cpp, section, sub

TABLE = Path(__file__).with_suffix(".inc").read_text()


def source():
    s = section(
        interior_warp.improved(),
        "constexpr double surf",
        "const double *C;",
        "constexpr double surf[132][6]={\n" + TABLE + "};\nint mode;\n",
    )
    s = section(
        s,
        "  if (D.hi()<=0",
        "  I x=g-g0,y=P-P0, fg=",
        """  if (D.hi()<1./512 || D.lo()>1 || P.hi()<1./512 || (P+D).hi()<.25 ||
      g.hi()<1./512 || (3*g).lo()>1 || (g*g*P).lo()>=7./128){
    excluded++;return true;
  }
  D=impose(D,I(.5,.5));
""",
    )
    s = sub(s, "6*g*P-4*P+P*P/g+2*D", "(6*g-4)*g*P+sq(P)+2*g*D")
    s = sub(s, "r.hi() < 0 || l.lo()", "(r.hi() < 0 && c.d.lo()<=.65) || l.lo()")
    s = sub(
        s,
        "auto q=seed(g,P,s,24,.375);",
        "auto q=seed(g,P,s,28, P.lo()>.4375 ? .375 : .5);",
    )
    s = sub(s, "k < 340", "k < 450")
    s = sub(s, "v > 1.125", "v > 1.5")
    s = sub(s, "lev>48||cells>50000", "lev>56||cells>400000")
    s = sub(
        s,
        "min(5*h,max(.045*h,.10*abs(s.x)))",
        "(mode==0 ? min(5*h,max(.045*h,.32*abs(s.x))) : min(3*h,max(.075*h,.25*abs(s.x))))",
    )
    s = sub(s, "assert(argc == 3);", "assert(argc == 4);")
    return (
        s[: s.index("  assert(i>=0&&i<11")]
        + r"""  mode=atoi(argv[3]);
  assert(i>=0&&i<11&&j>=0&&j<12);
  g0=(i+.5)/32.;P0=(j+.5)/16.;C=surf[12*i+j];
  I g(g0,1./64),P(P0,1./32), d=pred(g,P);
  assert(d.lo()>-2 && d.hi()<4);
  constexpr double q=1./32;
  bool ok;
  if(mode==0){
    ok=cover(g,P,I(-2.-q/2,2.-q/2))&&cover(g,P,I(2.+q/2,2.-q/2));
  }else{
    if(mode>0){
      assert(i==0 && mode>=5 && mode<=9);
      g=I(ldexp(.5,-mode),ldexp(.5,-mode));
    }else{
      assert(j==0 && mode<=-4 && mode>=-9);
      P=I(ldexp(.5,mode),ldexp(.5,mode));
    }
    ok=cover(g,P,I(0.,q));
  }
  printf("%d %d %d %ld %ld %ld %ld %d\n",i,j,mode,cells,proved,excluded,steps,depth);
  return !ok;
}
"""
    )


def check(exe, key):
    res = run([exe, *map(str, key)], capture_output=True, text=True)
    if res.returncode:
        raise RuntimeError((key, res.stdout, res.stderr))
    i, j, mode, cells, positive, excluded, steps, depth = map(int, res.stdout.split())
    if (i, j, mode) != key or cells != 2 * (positive + excluded) - (
        2 if mode == 0 else 1
    ):
        raise RuntimeError((key, res.stdout))
    return (
        Counter(cells=cells, positive=positive, excluded=excluded, steps=steps),
        depth,
    )


def replay(exe, keys, jobs, checker):
    def one(key):
        v, n = checker(exe, key)
        print(*key, *v.values(), n, flush=True)
        return v, n

    with ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(one, keys))
    print(
        len(keys),
        sum((v for v, n in results), Counter()),
        max(n for v, n in results),
        flush=True,
    )


def algebra():
    # Exact dyadics, including the last few decimals on large coefficients.
    grid = [
        tuple(Q(x) for x in row.strip("{},").split(",")) for row in TABLE.splitlines()
    ]
    assert len(grid) == 132
    assert all(
        len(row) == 6 and all((v * 65536).denominator == 1 for v in row) for row in grid
    )
    # H=P-g/2. The central pair of coarse tiles is bisected in H.
    assert Q(3, 16) - Q(1, 256) >= Q(11, 64) and Q(5, 16) == Q(20, 64)
    assert Q(1, 128) + Q(5, 16) + 1 < Q(3, 2)
    cells = 0
    u = Q(1, 32)
    for i in range(11):
        g0 = Q(2 * i + 1, 64)
        gm = max(Q(1, 128), i * u)
        gp = min(Q(1, 3), (i + 1) * u)
        row = grid[12 * i : 12 * i + 12]
        # Slope at fixed g. Positive jumps in f reduce the increase of S.
        jumps = 0
        slope = 10
        for j, (a, b, c, h, k, l) in enumerate(row):
            slope = min(slope, 2 * (1 - gp) - c - abs(k) * u / 2 - 2 * abs(l) * u)
            if j:
                A, B, C, H, K, L = row[j - 1]
                d = a - A - u * (c + C) + u * u * (l - L)
                e = b - B - u * (k + K)
                jumps += max(0, d + abs(e) * u / 2 + max(h - H, 0) * u * u / 4)
        assert 2 * u + jumps < slope / 24, (i, jumps, slope)
        for j, (a, b, c, h, k, l) in enumerate(row):
            p0 = Q(2 * j + 1, 32)

            def visit(g, G, p, P, depth):
                nonlocal cells
                cells += 1
                r, t = (G - g) / 2, (P - p) / 2
                x, y = g + r - g0, p + t - p0
                z = a + x * (b + h * x + k * y) + y * (c + l * y)
                d = (
                    z
                    - u
                    - abs(b + 2 * h * x + k * y) * r
                    - abs(c + k * x + 2 * l * y) * t
                    - abs(h) * r * r
                    - abs(k) * r * t
                    - abs(l) * t * t
                )
                if d >= 1 or 2 * g * p * d >= Q(32, 729) or g * g * p >= Q(7, 128):
                    return
                if (
                    2 * min((1 - g) * (p - G), (1 - G) * (p - G)) - (2 * z - d)
                    > -Q(15, 16)
                    and g + d > Q(15, 64)
                    and p + d > Q(29, 64)
                    and g + p + d > Q(183, 256) + 2 * G * G / 3
                    and 2 * g * p * d > Q(1, 640)
                ):
                    return
                assert depth < 20, (i, j, g, G, p, P, d)
                if r >= t:
                    visit(g, g + r, p, P, depth + 1)
                    visit(g + r, G, p, P, depth + 1)
                else:
                    visit(g, G, p, p + t, depth + 1)
                    visit(g, G, p + t, P, depth + 1)

            # The angular runs add g > 1/64 when P <= 3/16.
            lo = max(gm, Q(1, 64)) if j <= 2 else gm
            visit(lo, gp, max(2 * u, p0 - u), p0 + u, 0)
    print("Rational boxes", cells, flush=True)


def axis(fine):
    import interior_axis

    s = interior_axis.source()
    s = sub(s, "Y.lo()>M.hi()", "v.hi()<1./512 || Y.lo()>.375 || Y.hi()<.1875")
    s = sub(s, "ver == 2 ? .375", "ver == 2 ? .5")
    s = sub(s, "k < 340", "k < 450")
    s = sub(s, "v > 1.125", "v > 1.5")
    s = sub(s, "cells > 600000", "cells > 185000")
    s = (
        s[: s.index("  if(power<0){")]
        + r"""  assert(power>=6&&power<=9&&n>=11&&n<=23);
  double t=ldexp(.5,-power);
  ver=2; lo=1./512;upM=1.;ref=0.;beta=-.5;tilt=1.5;shear=1.;
  I st(.75,.75),g(t,t),H((n+.5)/64.,1./128);
  bool ok=cover(st,g,H);
      printf("power %d exponent %d cells %ld good %ld excluded %ld steps %ld depth %d\n",power,n,cells,proved,excluded,steps,depth);
    return !ok;
}
"""
    )
    if fine:
        s = sub(s, "cells > 185000", "cells > 380000")
        s = sub(s, "n>=11&&n<=23", "n>=11&&n<=33")
        s = sub(
            s,
            "  bool ok=cover(st,g,H);",
            """  if(n>=30){
    g=I(5./1024,3./1024);
    H=I((n+.5)/128.,1./256);
  }
  bool ok=cover(st,g,H);""",
        )
    return s


def main():
    from contact_middle import check as axis_check

    graphs = source()
    codes = {
        "outer": graphs,
        "pressure": graphs,
        "warp": graphs,
        "angular": graphs,
        "coarse": axis(False),
        "fine": axis(True),
    }
    groups = {
        "outer": [(i, j, 0) for i in range(11) for j in range(12)],
        "pressure": [(i, 0, -4) for i in range(11)],
        "warp": [(0, j, 7) for j in range(12) if j not in (3, 4)],
        "angular": [(0, j, 6) for j in (1, 2)],
        "coarse": [(n, 7) for n in range(11, 20) if n not in (15, 16)],
        "fine": [(n, 7) for n in range(30, 34)],
    }
    p = ArgumentParser(description=__doc__)
    p.add_argument("--part", choices=[*codes, "algebra"])
    p.add_argument("--source", choices=codes)
    p.add_argument("--jobs", type=int, default=4)
    opt = p.parse_args()
    if not __debug__ or opt.jobs < 1:
        p.error("Use positive jobs and enable assertions")
    for code, expected in zip(
        [graphs, codes["coarse"], codes["fine"]],
        [
            "c82e30283b6fbf3e624a8a82119bfcb7abf0a057a16a790b98f2669303e46bce",
            "cbc5991333ba6c72c432b60533aa214ffeefa2f0c55d9f77d844d19461569379",
            "e5296fcfcf8c986c88377dcdd6cf281e5b43d5dab6460ed0d7f41280ecb7ddb0",
        ],
    ):
        if sha256(code.encode()).hexdigest() != expected:
            raise RuntimeError("Review changes to the solver")
    if opt.source:
        print(codes[opt.source], end="")
        return
    if opt.part in (None, "algebra"):
        algebra()
    with TemporaryDirectory() as tmp:
        binaries = {}
        for name, keys in groups.items():
            if opt.part and name != opt.part:
                continue
            code = codes[name]
            if code not in binaries:
                exe = Path(tmp) / name
                src = exe.with_suffix(".cpp")
                src.write_text(code)
                compile_cpp(src, exe)
                binaries[code] = exe
            print(name, flush=True)
            replay(
                binaries[code],
                keys,
                opt.jobs,
                axis_check if name in ("coarse", "fine") else check,
            )


if __name__ == "__main__":
    main()
