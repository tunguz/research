"""Replay the low-pressure exclusions in band_lower.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import core_graph
from contact_middle import check as axis_check
from halfline_vertex import compile_cpp, sub


def source(j):
    s = core_graph.source()
    s = sub(
        s,
        "D.hi()<1./512 || D.lo()>1 || P.hi()<1./512 || (P+D).hi()<.25 ||\n      g.hi()<1./512 || (3*g).lo()>1 || (g*g*P).lo()>=7./128",
        """D.hi()<.125 || D.lo()>.875 || ((P+(35./256)*g).lo()>.125 && D.lo()>.75) ||
      (g.hi()<1./64 && P.hi()<=.1875) || ((g.lo()>15./64) && P.hi()<=5./32) ||
      ((g.lo()>.25) && P.hi()<=5./16) || g.lo()>1./3 || (g*g*P).lo()>=7./128""",
    )
    s = sub(
        s,
        "++cells;",
        '++cells;if(cells%25000==0){printf("log %ld %ld %d %.6g %.6g %.6g %ld\\n",cells,steps,lev,g.x,P.x,s.x,proved);fflush(stdout);}',
    )
    s = sub(s, "lev>56||cells>400000", "lev>56||cells>350000")
    s = sub(
        s,
        "mode==0 ? min(5*h,max(.045*h,.32*abs(s.x))) : min(3*h,max(.075*h,.25*abs(s.x)))",
        "min(3*h,max(.20*h,.34*abs(s.x)))",
    )
    s = (
        s[: s.index("  bool ok;")]
        + """  if(i==0)g=I(3./128,1./128);
  if(i==7 && j==1)g=I(29./128,1./128);
  bool ok=cover(g,P,I(0.,q));
"""
        + s[s.index('  printf("%d %d %d %ld') :]
    )
    if j == 2:
        s = sub(s, ".20*h,.34*abs(s.x)", ".45*h,.42*abs(s.x)")
    if j == 3:
        s = sub(s, "if(i==0)g=I(3./128,1./128);", "if(i==0)g=I(5./256,3./256);")
        s = sub(s, "constexpr double q=1./32;", "constexpr double q=1./512;")
        s = sub(s, ".20*h,.34*abs(s.x)", ".16*h,.34*abs(s.x)")
        s = sub(s, "cells>350000", "cells>450000")
    return s


def extension():
    s = source(3)
    s = sub(
        s,
        "  bool ok=cover(g,P,I(0.,q));",
        """  if(j==5)P=I(21./64,1./64);
  bool ok=cover(g,P,I(0.,q));""",
    )
    return sub(s, ".16*h,.34*abs(s.x)", ".085*h,.26*abs(s.x)")


def bottom():
    s = sub(extension(), "if(j==5)P=I(21./64,1./64);", "if(j==4)P=I(17./64,1./64);")
    return sub(s, ".085*h,.26*abs(s.x)", ".18*h,.34*abs(s.x)")


def triangle():
    return sub(extension(), "if (D.hi()<.125", "if ((P-g).lo()>1./32 || D.hi()<.125")


def near_affine():
    s = core_graph.axis(True)
    co = "\n".join(core_graph.TABLE.splitlines()[3::12][:3])
    s = sub(
        s,
        "bool trial(I sg",
        r"""constexpr double coeff[3][6]={
"""
        + co
        + """};
int tile;
bool trial(I sg""",
    )
    s = sub(s, "Y.lo()>.375", "Y.lo()>.25")
    s = sub(
        s,
        "    P = ver == 1 ? M : Y;",
        r"""    double g0=(2*tile+1)/64., p0=7./32;
    I x=v-g0,y=Y-p0;
    auto C=coeff[tile];
    I res=sg-(I(g0)+p0+C[0]+x*(I(1)+C[1]+x*C[3]+y*C[4])+y*(I(1)+C[2]+y*C[5]));
    if (res.lo()>1./512||res.hi()<-1./512){ excluded++;return true; }
    P = ver == 1 ? M : Y;""",
    )
    s = (
        s[: s.index("  assert(power>=6")]
        + """  tile=power;
  assert(power>=0&&power<=2&&n>=8&&n<=15);
  ver=2; lo=1./512;upM=1.;ref=0.;beta=-.5;tilt=1.5;shear=1.;
  I st(.75,1./16), g((2*tile+1)/64.,1./64), H((n+.5)/64.,1./128);
  if(tile==0)g=I(5./256,3./256);
"""
        + s[s.index("  bool ok=cover(st,g,H);") :]
    )
    return s


def sources():
    codes = {
        "lower": source(1),
        "middle": source(2),
        "upper": source(3),
        "axis": near_affine(),
        "extension": extension(),
        "bottom": bottom(),
        "triangle": triangle(),
    }
    hashes = {
        "lower": "4752836ee5e189b053c877692963bb0898dd2860e9ea4b8357a3dc37db0cac70",
        "middle": "b89a8e9f848e25a910f32aeaf6c0c28b668de30aea9f953975993af4cb0ebef9",
        "upper": "e673603209cd2521398de1dce61aaf5984e2417e7c8ed733d73f963510eaaf2d",
        "extension": "facee2d506d79cd60f08e4ae49caa8467f369bc1dfd2f27be373623d27808fb3",
        "triangle": "06191d354ca513743534ab38d945823e9774d7c9227a83b95695aba59832ba40",
        "bottom": "7b79e843261a968aa76246c41699c95fb983ea8a54681a7c0133189c3782e50d",
        "axis": "c988c6caa0f7f161a129751aca9386e0dd5299d2144885d61a7ed1d4b77fc4aa",
    }
    for name, s in codes.items():
        if sha256(s.encode()).hexdigest() != hashes[name]:
            raise RuntimeError("Review changes to " + name)
    return codes


def jobs():
    return dict(
        lower=[(i, 1, 1) for i in range(8)],
        middle=[(i, 2, 1) for i in range(8)],
        upper=[(i, 3, 1) for i in range(2, 8)],
        axis=[(n, 0) for n in range(11, 16)] + [(n, 1) for n in range(10, 15)],
        extension=[(7, 4, 1)],
        triangle=[(9, 5, 1)],
        bottom=[(i, 4, 1) for i in (5, 6)],
    )


def qmax(a, b, c, x, y):
    """Exact maximum of a + b*t + c*t*t on [x,y]."""
    assert x <= y
    vals = [a + x * (b + c * x), a + y * (b + c * y)]
    if c < 0 and x < -b / (2 * c) < y:
        vals.append(a - b * b / (4 * c))
    return max(vals)


def algebra():
    ratio_bounds = {}
    # Earlier stages need neither the narrowed band nor an upper pressure improvement.
    grid = [
        tuple(Q(x) for x in row.strip("{},").split(","))
        for row in core_graph.TABLE.splitlines()
    ]
    assert len(grid) == 132 and all(
        len(row) == 6 and all((x * 65536).denominator == 1 for x in row) for row in grid
    )
    r = Q(1, 64)
    # Initial s=g+P+D and H=P-g/2 ranges for the two tilted tiles.
    for i in (0, 1):
        g0 = (2 * i + 1) * r
        gm = max(g0 - r, Q(1, 128))
        gp = g0 + r
        assert Q(3, 16) - gp / 2 == (11 - i) * r
        assert Q(1, 4) - gm / 2 <= (16 - i) * r
        a, b, c, h, k, l = grid[12 * i + 3]
        assert abs(a + g0 + Q(7, 32) - Q(3, 4)) + abs(1 + b) * r + 2 * abs(
            1 + c
        ) * r + (abs(h) + 2 * abs(k) + 4 * abs(l)) * r * r + Q(1, 512) < Q(1, 16)
    for j0, U, q, negS, Dmax, Zmax in [
        (2, Q(3, 4), Q(1, 32), Q(11, 16), Q(3, 4), Q(3, 4)),
        (3, Q(3, 4), Q(1, 32), Q(1, 2), Q(5, 8), Q(2, 3)),
        (4, Q(5, 8), Q(1, 512), Q(7, 32), Q(1, 2), Q(17, 32)),
    ]:
        count = 0
        for i in range(11):
            g0 = (2 * i + 1) * r
            gm = max(g0 - r, Q(1, 128))
            gp = min(g0 + r, Q(1, 3))
            for j in range(j0, 12):
                a, b, c, h, k, l = grid[12 * i + j]
                p0 = Q(2 * j + 1, 32)
                p = p0 - 2 * r
                if i >= 8:
                    p = max(p, Q(5, 16))
                if j0 == 4 and i >= 5:
                    p = max(p, Q(9, 32) if i < 7 else Q(5, 16))
                if i >= 10:
                    p = max(p, Q(3, 8))
                if p >= min(U, p0 + 2 * r):
                    continue
                # On the triangular tile the lower endpoint is P=g+1/32,
                # elsewhere it is constant. Write it as p+t*x with x=g-g0.
                t = int((j0, i, j) == (4, 9, 5))
                if t:
                    p = g0 + Q(1, 32)
                if j0 == 4:
                    for g in [gm, gp]:
                        assert p + t * (g - g0) >= g + Q(1, 32)
                        assert abs(p + t * (g - g0) - p0) <= 2 * r
                assert c + abs(k) * r + 4 * abs(l) * r < 0
                y = p - p0
                d = a + c * y + l * y * y + q
                e = b + k * y + t * (c + 2 * l * y)
                h = h + k * t + l * t * t
                assert qmax(d, e, h, gm - g0, gp - g0) < Dmax
                assert qmax(d + g0, e + 1, h, gm - g0, gp - g0) < Zmax
                # Coefficients for the bound on -S along the lower endpoint.
                A = d - 2 * (1 - g0) * (p - g0)
                B = e + 2 * (p - g0) + 2 * (1 - t) * (1 - g0)
                C = h + 2 * (t - 1)
                assert qmax(A, B, C, gm - g0, gp - g0) < negS
                if j0 == 4:
                    assert qmax(A - g0, B - 1, C, gm - g0, gp - g0) < Q(1, 16)
                    assert qmax(
                        d + g0 - g0**2, e + 1 - 2 * g0, h - 1, gm - g0, gp - g0
                    ) < Q(1, 2) + Q(1, 512)
                    if i >= 1 and j <= 7:
                        # Use the second narrowing only after the pressure tests.
                        # Bound -S - 2(1-ratio)g(1-g) on the full g interval.
                        if j == 4:
                            ratio = Q(3, 14) if i < 5 else Q(2, 5)
                        elif i < 5 or (i < 10 and j >= 6) or j == 7:
                            ratio = Q(3, 4)
                        elif i < 10:
                            ratio = Q(9, 17)
                        else:
                            ratio = Q(23, 32)
                        z = 2 * (1 - ratio)
                        assert (
                            qmax(
                                A - Q(3, 2048) - z * g0 * (1 - g0),
                                B - z * (1 - 2 * g0),
                                C + z,
                                gm - g0,
                                gp - g0,
                            )
                            < 0
                        ), (i, j, ratio)
                        ratio_bounds[i, j] = ratio
                count += 1
        print("Exact tile bounds", j0, count, flush=True)

    return ratio_bounds


def check(exe, key):
    res = run([exe, *map(str, key)], text=True, capture_output=True)
    rows = res.stdout.strip().splitlines()
    if res.returncode or not rows or not all(r.startswith("log ") for r in rows[:-1]):
        raise RuntimeError((key, res.stdout, res.stderr))
    i, j, m, n, u, v, k, h = map(int, rows[-1].split())
    if (i, j, m) != key or n + 1 != 2 * (u + v) or min(u, v, k, h) < 0:
        raise RuntimeError((key, res.stdout))
    return Counter(cells=n, good=u, excluded=v, steps=k), h


def main():
    groups = jobs()
    p = ArgumentParser(description=__doc__)
    p.add_argument("--source", choices=groups)
    p.add_argument("--part", choices=[*groups, "algebra"])
    p.add_argument("--jobs", type=int, default=3)
    opt = p.parse_args()
    if not __debug__ or opt.jobs < 1:
        p.error("Use positive jobs and enable assertions")
    codes = sources()
    if opt.source:
        print(codes[opt.source], end="")
        return
    algebra()
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(opt.jobs) as pool:
        tasks = []
        for name, keys in groups.items():
            if opt.part and opt.part != name:
                continue
            exe = Path(tmp) / name
            src = exe.with_suffix(".cpp")
            src.write_text(codes[name])
            compile_cpp(src, exe)
            tasks.extend((exe, key) for key in keys)

        def worker(pair):
            exe, key = pair
            cnt, h = (axis_check if exe.name == "axis" else check)(exe, key)
            print("PASS", exe.name, key, dict(cnt), h, flush=True)
            return cnt, h

        if tasks:
            results = list(pool.map(worker, tasks))
            print(
                "Total",
                len(tasks),
                dict(sum((cnt for cnt, h in results), Counter())),
                max(h for cnt, h in results),
            )


if __name__ == "__main__":
    main()
