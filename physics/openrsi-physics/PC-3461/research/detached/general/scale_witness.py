"""Reusable outer walls and permitted offsets for the finite-time curvature proof.

The analytic argument and all guards are in scale_witness.md.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import band_contact
import core_graph
from halfline_vertex import compile_cpp, sub

HASH = {
    "upper": "7e0b6d0a310397e47447409f6e51a034eb85fb8d9c9411f0933d6c947cc6177a",
    "lower": "a8ab1c4ae1be37b8d51a0cb0c89ce741514474a99f3710ffc0cbac383d30146e",
    "strip": "44878f050d60f37d1e59d26fa20643e4c12fce6f6a75b99a84dd629875b81941",
}


def source(group):
    if group == "strip":
        s = band_contact.refined(False)
        s = sub(s, "I(-5*q/8,3*q/8)", "I(5*q/8,3*q/8)")
        s = sub(s, "P.hi()<.2421875", "P.hi()<.248")
        s = sub(s, "g.hi()<31./1024", "g.hi()<1./16")
        s = sub(s, "cells>180000", "cells>320000")
    else:
        s = sub(band_contact.source(), " || (g*g*P).lo()>=7./128", "")
        s = (
            s[: s.index("  constexpr double q=1./512;")]
            + """  if(mode==1) g=I(i/32.);
  if(mode==2) P=I(j/16.);
  assert(mode>=0 && mode<=2);
  bool ok=(mode==0 ? cover(g,P,I(1./512))
      : cover(g,P,I(1./512,1./1024)) && cover(g,P,I(-1./512,1./1024)));
"""
            + s[s.index('  printf("%d %d %d %ld') :]
        )
        if group == "lower":
            s = sub(
                s, "mode==0 ? cover(g,P,I(1./512))", "mode==0 ? cover(g,P,I(-1./512))"
            )
    assert sha256(s.encode()).hexdigest() == HASH[group]
    return s


def algebra():
    band_contact.verify_tiles()
    grid = [
        tuple(map(Q, row.strip("{},").split(",")))
        for row in core_graph.TABLE.splitlines()
    ]
    u = Q(1, 32)
    me = (1 + Q(81, 1024) ** 2) / 3
    assert Q(".3335") < me
    assert 8 * me**3 * (1 - me) ** 2 * (1 - 2 * me) < Q(".04388929")
    for i in range(2, 11):
        for j in range(3, 8):
            n = 12 * i + j
            a, b, c, h, k, l = grid[n]
            # Includes the complete seam tests and both wall heights.
            err = (
                abs(b) * u / 2
                + abs(c) * u
                + abs(h) * u * u / 4
                + abs(k) * u * u / 2
                + abs(l) * u * u
                + Q(3, 1024)
            )
            assert Q(7, 64) < a - err < a + err < Q(7, 8)
            assert j * 2 * u + a - err > Q(1, 4)
            if j > 3:
                A, B, C, H, K, L = grid[n - 1]
                delta = a - A - u * (c + C) + u * u * (l - L)
                e = b - B - u * (k + K)
                assert abs(delta) + abs(e) * u / 2 + abs(h - H) * u * u / 4 < Q(1, 1024)
            if i > 2:
                A, B, C, H, K, L = grid[n - 12]
                delta = a - A - (b + B) * u / 2 + (h - H) * u * u / 4
                e = c - C - (k + K) * u / 2
                assert abs(delta) + abs(e) * u + abs(l - L) * u * u < Q(1, 1024)
    print("PASS rational seam, jet and angular bounds", flush=True)


def keys(group):
    out = [
        (i, j, m)
        for i in range(2, 11)
        for j in range(3, 8)
        for m in ((0, 1, 2) if group == "upper" else (0,))
        if (m != 1 or i > 2) and (m != 2 or j > 3)
    ]
    assert len(set(out)) == len(out) == (121 if group == "upper" else 45)
    return out


def check(exe, key):
    r = run([exe, *map(str, key)], capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError((key, r.stdout, r.stderr))
    i, j, m, n, proved, x, steps, depth = map(int, r.stdout.split())
    assert (i, j, m) == key and proved == 0 and n == 2 * x - (2 if m else 1)
    assert n > 0 and min(steps, depth) >= 0
    return Counter(nodes=n, excluded=x, steps=steps), depth


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument(
        "--part", choices=["walls", "strip", "algebra", "all"], default="all"
    )
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Use assertions and positive worker count")
    algebra()
    for group in HASH:
        code = source(group)
        if args.part not in ("all", "strip" if group == "strip" else "walls"):
            continue
        print("Running", group, flush=True)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / (group + ".cpp")
            path.write_text(code)
            exe = path.with_suffix("")
            compile_cpp(path, exe)
            core_graph.replay(exe, keys(group), args.jobs, check)


if __name__ == "__main__":
    main()
