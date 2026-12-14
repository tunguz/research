"""Generate the tilted and jet solvers in TEN_BAND.md and replay the cover."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import eighth_flow
from middle_flow import compile_cpp
import ninth_band
import volume_cut

PARTS = ("turn", "tilt", "bridge", "axis")
FIRST = 449
SECOND = 462
BRIDGE = 475
JOIN = 480
SLOPES = (131, 127, 124, 120, 117, 113, 110, 107, 104, 101, 98, 95, 92)


def exp_bounds(x):
    assert 0 <= x <= Q(11, 2)
    s = sum(x**i / factorial(i) for i in range(32))
    return s, s + x**32 / factorial(32) / (1 - x / 33)


def A(m):
    return 2 * m**3 * (1 - m)


def K(m):
    return 4 * A(m) * (1 - m) * (1 - 2 * m)


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert Q(JOIN, 1024) == Q(15, 32) and Q(BRIDGE, 1024) == Q(".4638671875")
    assert FIRST == 449 and SECOND - FIRST == len(SLOPES)
    assert Q(".530001") ** 2 < 3 * Q(FIRST, 1024) - 1
    assert Q(".570001") ** 2 < 3 * Q(456, 1024) - 1 < Q(".579999") ** 2
    assert 3 * Q(SECOND, 1024) - 1 < Q(".599999") ** 2
    assert 1 / exp_bounds(Q(5))[1] > Q(".00651") > Q(81, 2**32) > Q(1, 2**48)
    assert exp_bounds(Q(45, 16))[0] > 16
    assert Q(6, 16) ** 2 < Q(16, 99)
    left = Q(15, 32)
    b = Q(BRIDGE, 1024)
    assert Q(".014531") < K(left) < Q(".014539") < K(b) < Q(".016589")
    assert b * (1 - b) / 2 > Q(1, 32)
    assert 1 / exp_bounds(9 * (3 * left - 1))[0] < Q(11, 64) ** 2
    assert 1 / exp_bounds(9 * (3 * b - 1))[0] < Q(12, 64) ** 2
    assert Q(".00651") > Q(2, 25) ** 2
    assert 1 / exp_bounds(10 * (3 * left - 1))[1] > Q(1, 8) ** 2
    assert Q(1, 2) * (1 - 2 * left) * 2 / Q(2, 25) < Q(7, 8)
    assert Q(1, 2) * (1 - 2 * b) * 2 / Q(1, 8) < Q(7, 8)
    print("PASS exact margins")


def slope(n):
    if n < SECOND:
        return Q(SLOPES[n - FIRST], 64)
    return 1 if n < 467 else Q(1, 2)


def tilted_tiles():
    for n in range(FIRST, BRIDGE):
        left, r = Q(n, 1024), Q(n + 1, 1024)
        w = slope(n) * Q(1, 2048)
        lo = 1 / exp_bounds(10 * (3 * r - 1))[1] - w
        hi = 1 / exp_bounds(9 * (3 * left - 1))[0] + w
        j0, j1 = int(256 * lo), int(256 * hi)
        assert 1 <= j0 <= j1 <= 16
        assert 0 < Q(j0, 256) - w <= lo <= hi <= Q(j1 + 1, 256)
        assert Q(j1 + 1, 256) + w < 1
        for j in range(j0, j1 + 1):
            yield "turn" if n < SECOND else "tilt", 1, j, n


def jet_tiles(part):
    # A box is necessary if any one angular panel passes all three overlaps.
    result = set()
    bridge = part == "bridge"
    panels = range(BRIDGE, JOIN) if bridge else range(JOIN, 512)
    for n in panels:
        left, r = Q(n, 1024), Q(n + 1, 1024)
        low = A(left) / exp_bounds(10 * (3 * r - 1))[1]
        high = A(r) / exp_bounds(9 * (3 * left - 1))[0]
        assert Q(".000601") < low < high < Q(".003299")
        if bridge:
            assert Q(".001851") < low < high < Q(".003199")
        lo, hi = K(r), K(left)
        for a in range(22):
            p, P = max(Q(a, 8), left * (1 - left) / 2), Q(a + 1, 8)
            for i in range(12 if bridge else 11):
                g, G = Q(i, 64), Q(i + 1, 64)
                if g * g * p > high or G * G * P < low:
                    continue
                for j in range(7):
                    d, D = Q(j, 8), Q(j + 1, 8)
                    if 2 * g * p * d > hi or 2 * G * P * D < lo:
                        continue
                    if 4 * p * low * d * d > hi * hi or 4 * P * high * D * D < lo * lo:
                        continue
                    result.add((part, a, i, j))
    assert len(result) == (86 if bridge else 122)
    yield from sorted(result)


def tiles():
    yield from tilted_tiles()
    yield from jet_tiles("bridge")
    yield from jet_tiles("axis")


def source(part):
    if part in ("turn", "tilt"):
        s = eighth_flow.source(8)
        digest = "adcea007cb7ee09097d149dbea4f5edd282a60fb553b6aa51044d3ee26e5c4e0"
    elif part in ("axis", "bridge"):
        s = ninth_band.band_solver()
        digest = "6a49026ad378f1c80c1aa96b7c68212e7364f82dffa6033b3e35f2f47dd8b8e0"
    else:
        raise ValueError(part)
    if sha256(s.encode()).hexdigest() != digest:
        raise ValueError("Review the upstream solver")

    def sub(old, new, count=1):
        nonlocal s
        if s.count(old) != count:
            raise ValueError(old)
        s = s.replace(old, new)

    if part in ("turn", "tilt"):
        sub(
            "t.hi()<.125 || t.lo()>.625 || (V-8*z).hi()<0",
            "(V-9*z).hi()<0 || (V-10*z).lo()>0",
        )
        sub("I b=r;", "I b=r*root(root(r));")
        sub("i < 39", "i < 24" if part == "turn" else "i < 32")
        if part == "turn":
            sub(
                "else if(c.d.hi()<.5799999)",
                """else if(c.d.lo()>.5300001 && c.d.hi()<.5799999){Mx=.319999;Px=.619999;Ex=.734374;Rx=1.099999;K=.90;C=.78;A0=1.68;Ac=.86;Ar=.34;upw=.92;lw=.24;}
    else if(c.d.lo()>.5700001 && c.d.hi()<.5999999){Mx=.229999;Px=.509999;Ex=.656249;Rx=1.099999;K=.88;C=.73;A0=1.58;Ac=.77;Ar=.37;upw=.90;lw=.22;}
    else if(c.d.hi()<.5799999)""",
            )
        a = s.index("  if (n < 368")
        b = s.index("  Test sol;", a)
        s = (
            s[:a]
            + """  if(side!=1 || n<448 || n>=512 || j<1 || j>=17) return 2;
  I m((n+.5)/1024,1./2048);
  I v((j+.5)/256,1./512);
  mref=m.x;
  tilt=-(n<453?1.5:n<467?1.:n<493?.5:.25);
"""
            + s[b:]
        )
        if part == "turn":
            sub("n<448 || n>=512", "n<449 || n>=462")
            sub(
                "tilt=-(n<453?1.5:n<467?1.:n<493?.5:.25);",
                "constexpr int sl[]={"
                + ",".join(map(str, SLOPES))
                + "};\n  tilt=-sl[n-449]/64.;",
            )
        return s

    sub(
        "K.lo()>.03546 || K.hi()<.02649 || (D-1.125*G).hi()<0 || (D-3.5625*G).lo()>0",
        "K.lo()>.01454",
    )
    sub(
        "(G*G*P).lo()>.0118 || (G*G*P).hi()<.00497",
        "(G*G*P).lo()>.0033 || (G*G*P).hi()<.0006",
    )
    sub("double l=.40625,r=.4375;", "double l=.46875,r=.5;")
    sub(
        "t.lo()>.125 || t.hi()<.0625",
        "t.lo()>.0625 || t.hi()<.0065 || (4*P-2*l*(1-l)).hi()<0",
    )
    sub("I q=root(root(t));", "I q=root(root(t)),b=q*root(root(q));")
    sub("(2*(1-G*q)*(A*q-G*G*G)-D*G*G).hi()<0", "(V-10*z).lo()>0")
    sub(
        "(2*(1-G*q)*(P-G*q*q*q)-D*q*q*q).hi()<0",
        "(2*(1-G*b)*(P-G*b*b*b)-D*b*b*b).hi()<0",
    )
    sub(
        "n<1 || n>87 || i<2 || i>21 || j<0 || j>=10",
        "n<0 || n>21 || i<0 || i>21 || j<0 || j>=16",
    )
    sub("(n+.5)/32,1./64", "(n+.5)/8,1./16", 2)
    sub("++restarts > 18000", "++restarts > 320000")
    if part == "bridge":
        sub("double l=.46875,r=.5;", "double l=.4638671875,r=.46875;")
        sub("K.lo()>.01454", "K.lo()>.01659 || K.hi()<.01453")
        sub(
            "(G*G*P).lo()>.0033 || (G*G*P).hi()<.0006",
            "(G*G*P).lo()>.0032 || (G*G*P).hi()<.00185",
        )
    return s


def record(key, result):
    name, *args = key
    line = volume_cut.record((5 if name in ("axis", "bridge") else 0, *args), result)
    return name + " " + line.split(maxsplit=1)[1]


def audit(lines, parts):
    expected = {job for job in tiles() if job[0] in parts}
    totals = {part: [0] * 7 for part in parts}
    levels = {part: 0 for part in parts}
    for line in lines:
        name, *fields = line.split()
        data = tuple(map(int, fields))
        key = (name, *data[:3])
        if key not in expected or len(data) != 10 or min(data[3:]) < 0:
            raise ValueError(line)
        expected.remove(key)
        cells, germs, steps, good, drops, cuts, depth = data[3:]
        roots = {"turn": 18, "tilt": 26, "axis": 1, "bridge": 1}[name]
        if (
            cells < roots
            or cells != 2 * (good + drops + cuts) - roots
            or not good + drops <= germs <= cells - cuts
            or (roots > 1 and cells != germs + cuts)
            or depth > (55 if roots == 1 else 61)
        ):
            raise ValueError(line)
        totals[name] = [x + y for x, y in zip(totals[name], (1, *data[3:-1]))]
        levels[name] = max(levels[name], depth)
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    print("Tiles, nodes, axis attempts, steps, tangent tests, exclusions, cuts, depth")
    for part in parts:
        print("PASS", part, *totals[part], levels[part])
    print("Total", *map(sum, zip(*totals.values())), max(levels.values()))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--part", choices=PARTS)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    args = ap.parse_args()
    margins()
    parts = (args.part,) if args.part else PARTS
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-ten-") as root:
        folder = Path(root)
        if args.source:
            args.source.mkdir()
        for part in parts:
            cpp = (args.source or folder) / (part + ".cpp")
            cpp.write_text(source(part))
            if not args.source:
                compile_cpp(cpp, folder / part)
        if args.source:
            return

        def attempt(key):
            name, *args = key
            res = run([folder / name, *map(str, args)], text=True, stdout=-1)
            if res.returncode:
                raise RuntimeError(f"Unresolved {key}\n{res.stdout}")
            return record(key, res.stdout)

        keys = [job for job in tiles() if job[0] in parts]
        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(attempt, keys))
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
