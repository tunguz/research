"""Replay SMALL_VOLUME.md using the volume-floor and tilted-strip solvers."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import volume_floor
import tilted_strip
from middle_flow import compile_cpp
from volume_cut import record

LABELS = ("jet", "lower", "upper")
UPPER_END = 424


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    m = Q(108, 256)
    k = 8*m**3*(1-m)**2*(1-2*m)
    assert k == Q(134730135, 4294967296)
    assert k > Q(1, 2**44) and 2*k**2 > Q(1, 512)
    assert 7*(3*m-1) < 2
    assert sum(Q(2)**i/factorial(i) for i in range(12)) + 2*Q(2)**12/factorial(12) < 8
    assert Q(6, 16)**2 < Q(16, 99)
    assert Q(1, 6) + Q(5, 16) == Q(23, 48)
    assert 2*m*(1-m)*(1-2*m) > Q(4, 53)
    assert 53**23 < 7**47
    assert Q(1, 6) + Q(1, 4) == Q(5, 12)
    assert 16**5 < Q(52, 16)**12
    assert Q(UPPER_END, 1024) == Q(53, 128)
    assert 3*Q(UPPER_END, 1024) - 1 < Q(1, 4)
    assert Q(416, 1024) == Q(104, 256)
    for n in range(416, UPPER_END):
        offset = (n-416)//4
        left, right = Q(n-416, 256), Q(n+1-416, 256)
        assert Q(4+offset, 64) - left <= Q(1, 16)
        assert Q(9+offset, 64) - right >= Q(1, 8)
        assert Q(4+offset, 64) - right >= Q(3, 64)
        assert Q(9+offset, 64) - left <= Q(9, 64)
    print("PASS exact margins", flush=True)


def source(name, folder):
    if name == "jet":
        s = volume_floor.source("scalar", folder)
        digest = "fc5ce8e2b504cf7a47406dd54c3ee86f84b8037e84193d73915a15f907998531"
    elif name == "lower":
        s = volume_floor.source("small", folder)
        digest = "d6b9b7996c3a927ccc433138ce4f7ef34fba4021eb36a67f8140b20fb4df3610"
    elif name in ("upper", "half"):
        s = tilted_strip.source()
        digest = "d4db449d4028bdb2dc3c27c38408b0f2defdafa5fbc62af1bac0c0929c5a6fb2"
    else:
        raise ValueError(name)
    if sha256(s.encode()).hexdigest() != digest:
        raise ValueError("Review the upstream solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if name == "jet":
        sub("I u=I(104.)/256;", "I u=I(108.)/256, l=I(104.)/256;")
        sub("if(t.lo()>0.125 ||", "if((K-8*l*l*l*(1-l)*(1-l)*(1-2*l)).lo()>0 || t.lo()>0.125 ||")
        sub("count > 1000000", "count > 1500000")
        return s
    if name == "lower":
        sub("n<90 || n>=104", "n<104 || n>=108")
        sub("j<4 || j>=10", "j<5 || j>=10")
        sub("if (false)", "if (cone(u,c))")
        return s

    sub("tilt = -16.;", "tilt = -4.;")
    sub("a.m - 11. / 32", "a.m - 13. / 32")
    sub("j<20 || j>=26 || n<350 || n>=363",
        "j<4+(n-416)/4 || j>=9+(n-416)/4 || n<416 || n>=432")
    sub("I v((j+.5)/32,1./64);", "I v((j+.5)/64,1./128);")
    sub("(V-7*z).hi()<0 || (V-12*z).lo()>0",
        "(V-7*z).hi()<0 || t.hi()<.0625 || t.lo()>.125")
    sub("i = 11; i < 22", "i = 6; i < 52")
    if name == "half":
        sub("c.d.hi() > .30 - 1e-9", "c.d.hi() > .50 - 1e-9")
        sub("1.199999999 || P.hi() > 1.999999999 || E.mag() > 1.499999999",
            "1.099999999 || P.hi() > .779999999 || E.mag() > .749999999")
        i = s.index("    return (cap <= 1.19999999")
        return (
            s[:i]
            + """    return (cap <= .35999999 && pass(.50,.94,.96,2.08-.21*(1+R.hi()),1.11));
"""
            + s[s.index("  } catch (Bad &)", i):]
        )
    sub("c.d.hi() > .30 - 1e-9", "c.d.hi() > .58 - 1e-9")
    sub("1.199999999 || P.hi() > 1.999999999 || E.mag() > 1.499999999",
        "1.099999999 || P.hi() > .329999999 || E.mag() > .499999999")
    i = s.index("    return (cap <= 1.19999999")
    return (
        s[:i]
        + """    return (cap <= .15999999 && pass(.50,.85,.73,1.49-.28*(1+R.hi()),.69)) ||
           (cap <= .09999999 && P.hi() < .149999999 && E.mag()<.390624999 &&
             pass(.58,.82,.64,1.41-.39*(1+R.hi()),.60));
"""
        + s[s.index("  } catch (Bad &)", i):]
    )


def tiles():
    yield "jet", 0
    for n in range(104, 108):
        for j in range(5, 10):
            yield "lower", j, n
    for n in range(416, UPPER_END):
        first = 4+(n-416)//4
        for j in range(first, first+5):
            yield "upper", j, n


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
        roots = dict(jet=1, lower=106, upper=46)[name]
        if (
            nodes < roots
            or nodes != 2*(good+drops+cuts)-roots
            or depth > (57 if name == "jet" else 61)
            or not drops+good <= germs <= nodes-cuts
            or (name != "jet" and nodes != germs+cuts)
            or (name == "jet" and good)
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
    with TemporaryDirectory(prefix="pc3461-edge-") as root:
        folder = Path(root)
        if args.source:
            args.source.mkdir()
        solvers = (*parts, "half") if "upper" in parts else parts
        for name in solvers:
            cpp = (args.source or folder) / (name + ".cpp")
            cpp.write_text(source(name, folder))
            if not args.source:
                compile_cpp(cpp, folder / name)
        if args.source:
            return

        def attempt(key):
            name, *args = key
            solver = "half" if key == ("upper", 9, 423) else name
            res = run([folder / solver, "1", *map(str, args)], text=True, stdout=-1)
            if res.returncode:
                raise RuntimeError(f"Unresolved {key}\n{res.stdout}")
            code = 6 if name == "jet" else 0
            counts = record((code, 1, *args), res.stdout)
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
