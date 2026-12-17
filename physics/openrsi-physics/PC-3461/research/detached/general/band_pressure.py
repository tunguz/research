"""Prove the pressure exclusions in band_pressure.md using the raw-jet cover."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from math import comb
from tempfile import TemporaryDirectory

import core_graph
import below_warp
import interior_warp
from halfline_vertex import compile_cpp, section, sub


def source():
    s = core_graph.source()
    s = sub(
        s,
        "  D=impose(D,I(.5,.5));",
        """  I H=D+(109./256)*g, S=2*(1-g)*(P-g)-D;
  if(H.hi()<13./64 || H.lo()>(mode==1?.25:.5) || D.hi()<.125 || S.lo()>1 ||
     g.hi()<1./128 || (g+D).hi()<15./64 ||
     (g+P+D-2*sq(g)/3).hi()<183./256){
    excluded++;return true;
  }
  D=impose(D,I(.5,.375));""",
    )
    s = section(
        s,
        "  bool ok;\n  if(mode==0)",
        '  printf("%d %d %d %ld',
        """  assert((mode==1&&j>=10)||(mode==2&&j>=8));
  bool ok=cover(g,P,I(0.,q));
""",
    )
    return s


def lowersrc():
    s = source()
    s = sub(s, "H.lo()>(mode==1?.25:.5) || ", "")
    s = sub(s, "assert((mode==1&&j>=10)||(mode==2&&j>=8));", "assert(mode==3&&j>=5);")
    return s


def narrowsrc():
    s = lowersrc()
    s = sub(s, "assert(mode==3&&j>=5);", "assert(mode==4&&j>=5&&j<=7);")
    s = sub(s, "constexpr double q=1./32;", "constexpr double q=1./512;")
    return s


def extrema(A, B, C, x, y):
    values = [(C * t + B) * t + A for t in (x, y)]
    if C:
        z = -B / (2 * C)
        if x < z < y:
            values.append((C * z + B) * z + A)
    return min(values), max(values)


def bernstein(i, j):
    f = tuple(
        Q(x) for x in core_graph.TABLE.splitlines()[12 * i + j].strip("{},").split(",")
    )
    a, b, c, h, k, l = f
    x, y = -Q(1, 64), -Q(1, 32)
    B = {
        (0, 0): a + x * (b + x * h + y * k) + y * (c + y * l) - Q(1, 512),
        (1, 0): (b + 2 * x * h + y * k) / 32,
        (0, 1): (c + x * k + 2 * y * l) / 16,
        (2, 0): h / 1024,
        (1, 1): k / 512,
        (0, 2): l / 256,
    }
    T = {}
    for (u, v), value in B.items():
        for r, z in [(0, i), (1, 1)]:
            for s, w in [(0, j), (1, 1)]:
                key = (u + r, v + s)
                T[key] = T.get(key, 0) + value * z * w / 256

    def coeff(a, b):
        return sum(
            value * Q(comb(a, u) * comb(b, v), comb(3, u) * comb(3, v))
            for (u, v), value in T.items()
            if a >= u and b >= v
        )

    return min(coeff(r, s) for r in range(4) for s in range(4))


def estimates():
    # The four remaining warp tiles for P >= 7/16.
    for i, bound in enumerate(
        [Q(81, 2048), Q(675, 16384), Q(173, 4096), Q(173, 4096)], start=7
    ):
        assert bernstein(i, 7) > bound
    assert bernstein(10, 6) > Q(173, 4096)

    coeff = [
        tuple(Q(x) for x in r.strip("{},").split(","))
        for r in core_graph.TABLE.splitlines()
    ]
    q = Q(1, 32)
    beta = Q(109, 256)
    for i in range(11):
        g0 = (i + Q(1, 2)) * q
        x = max(Q(1, 128) - g0, -q / 2)
        y = min(q / 2, Q(1, 3) - g0)
        first = 1 if i < 8 else (5 if i < 10 else 6)
        for j in range(first, 8 if i >= 7 else 7):
            a, b, c, h, k, l = coeff[12 * i + j]
            assert c + abs(k) * q / 2 + 2 * abs(l) * q < 0
            # On the last tile P<15/32, so take its center in P.
            v = 0 if (i, j) == (10, 7) else q
            P = (2 * j + 1) * q + v
            a0 = a + c * v + l * v * v - (Q(1, 512) if j >= 3 else q)
            b0 = b + k * v
            if i >= 1:
                c0 = 2 * (1 - g0) * (P - g0) + g0 - a0
                c1 = 4 * g0 - 2 - 2 * P + 1 - b0
                assert extrema(c0, c1, 2 - h, x, y)[1] < Q(19, 40)
            if j == 7 or i >= 8:
                assert extrema(a0, b0, h, x, y)[0] > Q(35, 256)
                assert extrema(a0 + beta * g0, b0 + beta, h, x, y)[0] > Q(69, 256)
                assert extrema(a0 + g0, b0 + 1, h, x, y)[0] > Q(47, 128)
                continue
            assert extrema(a0, b0, h, x, y)[0] > Q(3, 16)
            assert extrema(a0 + beta * g0, b0 + beta, h, x, y)[0] > Q(19, 64) - Q(
                1, 1024
            )
            assert extrema(a0 + g0, b0 + 1, h, x, y)[0] > Q(47, 128)
            # S+3g/2 is bounded above by its comparison expression at the same edge.
            c0 = 2 * (1 - g0) * (P - g0) + Q(3, 2) * g0 - a0
            c1 = 4 * g0 - 2 - 2 * P + Q(3, 2) - b0
            assert extrema(c0, c1, 2 - h, x, y)[1] < Q(1, 2)

    assert Q(0.0438893) - Q(1, 256) < Q(675, 16384)


def angle_source():
    s = below_warp.angle_source()
    s = section(
        s,
        "  int b=atoi(argv[3]);",
        "  bool ok=cover(g,P,I(1./512",
        """  int b=atoi(argv[3]); assert(b>=0&&b<8);
  I g((i+.5)/64.,1./128),P((j+.5)/32.,1./64);
  if(b>=1){
   int n=(1<<(b-1));
   int h=atoi(argv[4]);assert(h>=0 && h<n);
   P=I((j+(h+.5)/n)/32.,1./(64*n));
  }
""",
    )
    s = sub(s, "argc == 4", "argc == 5")
    s = sub(s, "assert(i>=0&&i<11&&j>=0&&j<16);", "assert(i>=18&&i<22&&j>=14&&j<18);")
    s = sub(
        s,
        "g0=.5-(2*i+1)/128.;P0=(2*j+1)/64.;C=surf[16*i+j];",
        "g0=(i+.5)/64.;P0=(2*j+1)/64.;C=surf[0];",
    )
    s = sub(s, "cells>95000", "cells>175000")
    return s


def angle_check(exe, key):
    from subprocess import run

    r = run([exe, *map(str, key)], text=True, capture_output=True)
    lines = r.stdout.splitlines()
    if r.returncode or not lines or any(not t.startswith("trace ") for t in lines[:-1]):
        raise RuntimeError((key, r.stdout, r.stderr))
    return interior_warp.parse(lines[-1], key[:2])


def main():
    variants = {
        "upper": source(),
        "middle": source(),
        "lower": narrowsrc(),
        "angle": angle_source(),
    }
    groups = {
        "upper": [(i, j, 1) for i in range(11) for j in (10, 11)],
        "middle": [(i, j, 2) for i in range(11) for j in (8, 9)],
        "lower": [(i, 7, 4) for i in range(7)],
        "angle": [(i, 15, 0, 0) for i in (18, 20)],
    }
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--part", choices=[*groups, "algebra"])
    p.add_argument("--source", choices=groups)
    opt = p.parse_args()
    if not __debug__ or opt.jobs < 1:
        p.error("Enable assertions and use a positive job count")
    for group, code in variants.items():
        expected = (
            "dc0f80c4def1603f8a55a1d3645ac1f6e124315caa3cd35a4e7b63a1c38a7cb8"
            if group == "lower"
            else "a04a3d6f2c889f5dc1cd8e633a8156783e58065e058735853f7fb8b052840d08"
        )
        if group == "angle":
            expected = (
                "fc008b01895e4ed7bf3c0bfac569ac4a446e38eb7939283c5261259ba9d4176e"
            )
        if sha256(code.encode()).hexdigest() != expected:
            raise RuntimeError("Review the changed chart in " + group)
    if opt.source:
        print(variants[opt.source], end="")
        return
    estimates()
    print("Rational margins passed", flush=True)
    with TemporaryDirectory() as tmp:
        binaries = {}
        for name, tasks in groups.items():
            if opt.part and opt.part != name:
                continue
            code = variants[name]
            if code not in binaries:
                exe = Path(tmp) / name
                src = exe.with_suffix(".cpp")
                src.write_text(code)
                compile_cpp(src, exe)
                binaries[code] = exe
            print(name, flush=True)
            core_graph.replay(
                binaries[code],
                tasks,
                opt.jobs,
                angle_check if name == "angle" else core_graph.check,
            )


if __name__ == "__main__":
    main()
