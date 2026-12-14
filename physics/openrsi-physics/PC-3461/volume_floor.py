"""Regenerate and verify the angular extension in VOLUME_FLOOR.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import tilted_strip
import volume_cut
from middle_flow import compile_cpp

LABELS = ("scalar", "tilted", "middle", "small")


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")

    def angular(m):
        return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)

    def exp(x):
        assert 0 <= x <= 1
        lo = sum(x**j / factorial(j) for j in range(12))
        return lo, lo + 2 * x**12 / factorial(12)

    a, b, c = Q(17, 48), Q(92, 256), Q(104, 256)
    assert Q(90, 256) < Q(362, 1024) < a < b == Q(368, 1024)
    assert angular(b) == Q(184074543, 4294967296)
    assert angular(c) == Q(2379351, 67108864)
    fraction = 100 * (1 - Q(729, 32) * angular(b))
    assert Q("2.363676") < fraction < Q("2.363677")
    assert angular(c) > Q(1, 2**44)
    assert 2 * angular(c)**2 > Q(1, 512)
    assert 7 * (3 * c - 1) < 2 and exp(Q(1))[1]**2 < 8
    # Small-t chart. X^(47/23) < 45 by the competing bounds.
    assert 2 * c * (1 - c) * (1 - 2*c) > Q(4, 45)
    assert Q(1, 6) + Q(5, 16) == Q(23, 48)
    assert 45**23 < 7**47
    assert Q(16, 99) > Q(6, 16)**2
    # Middle chart.
    assert Q(1, 6) + Q(1, 4) == Q(5, 12)
    assert 8**5 < Q(39, 16)**12
    assert exp(Q(3, 4))[0] > 2
    # Tilted chart. Check endpoints for a convex upper bound and for
    # the affine minorant to exp(-12z) based at z = 1/16.
    z0, z1 = 3 * a - 1, 3 * b - 1
    assert z0 == Q(1, 16) and z1 == Q(5, 64)
    # X limits at V=15/16. The affine polynomial increases with
    # B for 0<y^3<B and decreases with the input y.
    bot, top = exp(Q(15, 64))
    r0, r1 = 1 / top, 1 / bot
    for j in range(64):
        lo = a + (b-a) * j / 64
        h = a + (b-a) * (j+1) / 64
        y, v = Q(11, 16)*h*r1, Q(22, 16)*lo*r0**3
        B = 2*lo**3*(1-lo)*r0**4
        D = 2*h**3*(1-h)*r1**4
        assert 0 < y**3 < B < D and 0 < v**3 < D
        assert 4*(1-y)*B*(B-y**3) > angular(lo)*y**3
        assert 4*(1-v)*D*(D-v**3) < angular(h)*v**3
    for z in (z0, z1):
        shift = Q(16, 3) * (z - Q(1, 32))
        assert 1 / exp(7 * z)[0] + shift < Q(27, 32)
        assert (1 - 12 * (z - z0)) / exp(12 * z0)[1] + shift > Q(20, 32)
    assert Q(20, 32) - 16 * (b - Q(11, 32)) > 0
    assert Q(27, 32) - 16 * (Q(362, 1024) - Q(11, 32)) < 1
    print("PASS exact volume and angular bounds", flush=True)


def source(part, folder):
    scalar = part == "scalar"
    s = volume_cut.source(6, folder) if scalar else tilted_strip.source()
    digest = (
        "d229f06e014f3c94f174c9ebcd25ded2a81d099ac50e268298c13cf270548475"
        if scalar else "d4db449d4028bdb2dc3c27c38408b0f2defdafa5fbc62af1bac0c0929c5a6fb2"
    )
    if sha256(s.encode()).hexdigest() != digest:
        raise ValueError("Review the upstream solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if scalar:
        sub("I(4., 4.)", "I(1.375,1.375)")
        sub("I(32., 32.)", "I(2.,2.)")
        sub(
            "if(D.hi()<4. && (4*A*P*D*D).hi()<.5){++charts; return true;}",
            """I u=I(104.)/256;
    I k0=8*u*u*u*(1-u)*(1-u)*(1-2*u);
    if(t.lo()>0.125 || K.hi()<k0.lo()){++cuts;return true;}""",
        )
        return s
    if part == "tilted":
        sub("j>=26 || n<350 || n>=363", "j>=27 || n<362 || n>=368")
        return s

    sub("tilt = -16.;", "tilt = 0.;")
    sub("I m((n+.5)/1024,1./2048)", "I m((n+.5)/256,1./512)")
    if part == "middle":
        sub("j<20 || j>=26 || n<350 || n>=363", "j<4 || j>=16 || n<90 || n>=92")
        sub("i = 11; i < 22", "i = 6; i < 39")
        sub("(V-7*z).hi()<0 || (V-12*z).lo()>0", "(V-12*z).hi()<0")
        return s

    if part != "small":
        raise ValueError(part)
    sub("j<20 || j>=26 || n<350 || n>=363", "j<4 || j>=10 || n<90 || n>=104")
    sub("i = 11; i < 22", "i = 6; i < 112")
    sub("I v((j+.5)/32,1./64);", "I v(ldexp(1.5,-j),ldexp(.5,-j));")
    sub("(V-7*z).hi()<0 || (V-12*z).lo()>0", "(V-7*z).hi()<0")
    s = (
        s[:s.index("      I h=t3;")]
        + """      if(g.hi()<.0625 || D.lo()>4 || P.lo()>2.75){++cut;return true;}

      I r=root(rt),b=r*root(root(r));
      if((2*(1-g*b)*(P-g*b*b*b)-D*b*b*b).hi()<0 ||
         ((r-g).lo()>0&&(2*(r-g)*(P*r*r*r-g)-D*r).lo()>0)){
        ++cut;return true;
      }
      (void)t3;
"""
        + s[s.index("    }\n    if (test(a, Pars(m, t), 1))"):]
    )
    sub("if (slowCut(u, c, outer) || cone(u, c))", "if (false)")
    sub("++restarts > 180000", "++restarts > 30000")
    return s


def tiles():
    yield "scalar", 0
    for n in range(362, 368):
        for j in range(20, 27):
            yield "tilted", j, n
    for n in range(90, 92):
        for j in range(4, 16):
            yield "middle", j, n
    for n in range(90, 104):
        for j in range(4, 10):
            yield "small", j, n


def audit(lines, parts):
    expected = {key for key in tiles() if key[0] in parts}
    totals = {p: [0]*7 for p in parts}
    levels = {p: 0 for p in parts}
    for line in lines:
        name, *fields = line.split()
        data = tuple(map(int, fields))
        key = (name, *data[:-7])
        if key not in expected or min(data[-7:]) < 0:
            raise ValueError(line)
        expected.remove(key)
        nodes, germs, work, good, drops, cuts, depth = data[-7:]
        roots = dict(scalar=1, tilted=11, middle=33, small=106)[name]
        if (
            nodes < roots
            or nodes != 2 * (good + drops + cuts) - roots
            or depth > (57 if name == "scalar" else 61)
            or not drops + good <= germs <= nodes - cuts
            or (name != "scalar" and nodes != germs + cuts)
            or (name in ("scalar", "small") and good)
        ):
            raise ValueError(line)
        totals[name] = [x+y for x, y in zip(totals[name], (1, *data[-7:-1]))]
        levels[name] = max(levels[name], depth)
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    print("Tiles, cells, axis attempts, steps, tangent tests, exclusions, cuts, depth")
    for name in parts:
        print("PASS", name, *totals[name], levels[name])
    print("Total", *map(sum, zip(*totals.values())), max(levels.values()))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--part", choices=LABELS)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    args = ap.parse_args()
    margins()
    parts = (args.part,) if args.part else LABELS
    if args.audit:
        print("Tile counts only, no integrations")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-floor-") as root:
        folder = Path(root)
        if args.source:
            args.source.mkdir()
        for name in parts:
            cpp = (args.source or folder) / (name + ".cpp")
            cpp.write_text(source(name, folder))
            if not args.source:
                compile_cpp(cpp, folder / name)
        if args.source:
            return

        def attempt(key):
            name, *args = key
            res = run([folder / name, "1", *map(str, args)], text=True, stdout=-1)
            if res.returncode:
                raise RuntimeError(f"Unresolved {key}\n{res.stdout}")
            code = 6 if name == "scalar" else 0
            counts = volume_cut.record((code, 1, *args), res.stdout)
            return name + " " + counts.split(maxsplit=2)[2]

        keys = [key for key in tiles() if key[0] in parts]
        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(attempt, keys))
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
