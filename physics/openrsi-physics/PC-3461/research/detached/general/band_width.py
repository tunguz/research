"""Replay the two narrower bands and exact two-slope test in band_width.md."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import core_graph as core
from halfline_vertex import compile_cpp, sub, section

GRID = [
    tuple(Q(x) for x in row.strip("{},").split(",")) for row in core.TABLE.splitlines()
]


def surface():
    s = core.source()
    s = sub(
        s,
        "  I x=g-g0,y=P-P0, fg=",
        r"""  if(g.hi()<=1./128 || g.lo()>=10921./32768 || D.lo()>=.875 || D.hi()<=.125 ||
     (P.hi()<=.1875 && g.hi()<=1./64) || (g.lo()>=.25 && P.hi()<=.3125) ||
     (g.lo()>=.3125 && P.hi()<=.375)){
    excluded++;return true;
  }
  I x=g-g0,y=P-P0, fg=""",
    )
    s = sub(
        s,
        "if(kv.lo()>.04388929",
        """if((g.lo()>=.234375 && kv.hi()<=1./32) ||
     (g.lo()>=.25 && kv.hi()<=5./128) ||
     (g.lo()>=.28125 && kv.hi()<=675./16384) ||
     kv.lo()>.04388929""",
    )
    return s


def source(deep):
    s = surface()
    if deep:
        s = sub(
            s,
            "min(3*h,max(.075*h,.25*abs(s.x)))",
            "min(1.5*h,max(.025*h,.105*abs(s.x)))",
        )
        s = sub(s, "cells>400000", "cells>280000")
        return section(
            s,
            "  bool ok;",
            '  printf("%d %d %d',
            """  assert(mode>=1 && mode<=12);
  double w=mode/8192., z=q/16;
  bool ok=cover(g,P,I(-(z+w)/2,(z-w)/2))&&cover(g,P,I((z+w)/2,(z-w)/2));
""",
        )
    s = sub(
        s, "min(3*h,max(.075*h,.25*abs(s.x)))", "min(1.5*h,max(.04*h,.115*abs(s.x)))"
    )
    s = sub(s, "cells>400000", "cells>220000")
    return section(
        s,
        "  bool ok;",
        '  printf("%d %d %d',
        r"""  assert(mode>=0&&mode<=16);
  double w=mode?ldexp(1.,-mode):0.;
  bool ok=cover(g,P,I(-(q+w)/2,(q-w)/2))&&cover(g,P,I((q+w)/2,(q-w)/2));
""",
    )


def fine():
    s = sub(
        source(True),
        "min(1.5*h,max(.025*h,.105*abs(s.x)))",
        "min(.4*h,max(.016*h,.045*abs(s.x)))",
    )
    return sub(s, "cells>280000", "cells>115000")


def numerator(i, j):
    return 5 if j == 3 else 4


def keys(deep):
    return [
        (i, j, numerator(i, j) if deep else 9)
        for i in range(11)
        for j in range(3, 8 if deep else 10)
        if not ((i >= 8 and j < 5) or (i >= 10 and j < 6))
    ]


def groups():
    # Only the subdivision weights and work limit differ in the fine runs.
    selected = {(9, 6), (10, 6), (9, 7), (8, 6), (8, 5), (8, 7), (7, 5), (7, 6)}
    result = {
        "outer": keys(False),
        "inner": [k for k in keys(True) if k[:2] not in selected],
        "fine": [k for k in keys(True) if k[:2] in selected],
    }
    assert [len(v) for v in result.values()] == [70, 40, 8]
    return result


def algebra():
    assert len(GRID) == 132 and Q(1, 24) < Q(1, 16)
    assert Q(5, 16) ** 2 * Q(9, 16) > Q(7, 128)
    for deep, denominator in [(False, 400), (True, 1600)]:
        assert len(keys(deep)) == (48 if deep else 70)
        for i in range(11):
            gmax = min(Q(10921, 32768), Q(i + 1, 32))
            previous = None
            for j in range(3, 8 if deep else 9 if i == 10 else 10):
                f = GRID[12 * i + j]
                a, b, c, h, k, l = f
                u = Q(1, 32)
                w = Q(numerator(i, j), 8192) if deep else Q(1, 512)
                r = 2 * (1 - gmax) - c - abs(k) * u / 2 - 2 * abs(l) * u
                assert 2 * w * denominator < r, (deep, i, j, w, r)
                if previous:
                    (A, B, C, H, K, L), old, prev_w = previous
                    d = a - A - u * (c + C) + u * u * (l - L)
                    e = b - B - u * (k + K)
                    jump = max(0, d + abs(e) * u / 2 + max(h - H, 0) * u * u / 4)
                    assert denominator * (w + prev_w + jump) < min(r, old), (
                        deep,
                        i,
                        j,
                        jump,
                        r,
                        old,
                    )
                previous = f, r, w
    for p in [Q(3, 16), Q(1, 2)]:
        assert Q(32, 729) / p + Q(8, 9) * p < Q(8, 15)
    assert Q(8, 15) / 1600 == Q(1, 3000)
    print("PASS exact slope and angular diameters")


def check(exe, key, roots):
    res = run([exe, *map(str, key)], capture_output=True, text=True)
    if res.returncode:
        raise RuntimeError((key, res.stdout, res.stderr))
    i, j, mode, cells, positive, excluded, steps, depth = map(int, res.stdout.split())
    if (
        (i, j, mode) != key
        or cells + roots != 2 * (positive + excluded)
        or min(cells, steps) <= 0
        or min(positive, excluded, depth) < 0
    ):
        raise RuntimeError((key, res.stdout))
    return (
        Counter(cells=cells, positive=positive, excluded=excluded, steps=steps),
        depth,
    )


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--part", choices=[*groups(), "algebra"])
    p.add_argument("--source", choices=list(groups()))
    args = p.parse_args()
    if not __debug__ or args.jobs < 1:
        p.error("Use a positive job count and enable assertions")
    codes = {"outer": source(False), "inner": source(True), "fine": fine()}
    for name, digest in [
        ("outer", "ae16d778936c6ae54cc8d2323db695328a17f471f69e0a9b348d9924c3041e17"),
        ("inner", "8409e0b1b0edd2d6c3818ab8c4a98a84663c7e49975a4ebd05373c1d331de570"),
        ("fine", "c902a85c61e8a630211472558d07f2213d5bf7dd95a175453fba23246ff3ac15"),
    ]:
        if sha256(codes[name].encode()).hexdigest() != digest:
            raise RuntimeError("Review the changed solver " + name)
    if args.source:
        print(codes[args.source], end="")
        return
    algebra()
    with TemporaryDirectory() as folder:
        for name, code in codes.items():
            if args.part and name != args.part:
                continue
            exe = Path(folder) / name
            cpp = exe.with_suffix(".cpp")
            cpp.write_text(code)
            compile_cpp(cpp, exe)
            print(name, flush=True)
            core.replay(
                exe,
                groups()[name],
                args.jobs,
                lambda file, key: check(file, key, 2),
            )


if __name__ == "__main__":
    main()
