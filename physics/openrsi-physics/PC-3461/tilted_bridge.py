"""Replay the full signed band in TILTED_BRIDGE.md with Clang C++20."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import tilted_strip
from middle_flow import FLAGS, compile_cpp
from volume_cut import record


ROOT = Path(__file__).resolve().parent


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")

    def exp(x):
        assert 0 <= x <= 1
        a = sum(x**i / factorial(i) for i in range(12))
        return a, a + 2 * x**12 / factorial(12)

    lo, h = Q(5, 64), Q(1, 8)
    assert (1+lo) / 3 == Q(368, 1024) == Q(92, 256)
    assert (1+h) / 3 == Q(384, 1024)
    assert Q(376, 1024) == Q(94, 256)
    assert Q(".270001")**2 < lo and h < Q(".359999")**2
    for z in (lo, h):
        assert 1 / exp(7*z)[0] + 4*(z-lo) < Q(20, 32)
        assert (1-8*(z-lo)) / exp(8*lo)[1] + 4*(z-lo) > Q(16, 32)
    assert Q(16, 32) - 4*(h-lo) > Q(1, 8)
    r = exp(Q(5, 12))[1]
    assert Q(10, 16) < 1/r and r < Q(25, 16)
    # Angular contact and incoming cone.
    assert Q(".28") > Q(".22")*Q("1.25")
    assert -2 + Q("2.2")*Q("2.98")*Q("1.25")**2 > Q("2.4")*Q("3.2")
    assert Q("1.48")*Q("2.98") > 1
    assert ((2 + Q("2.4") * (1 + Q(".36")**2 * Q("1.48"))) /
            (Q("2.2") - Q("2.4") * Q(".16"))) < Q("1.7")**2
    print("PASS exact tilted and cone bounds", flush=True)


def cone():
    parent = ROOT / "all_cone.cpp"
    common = ROOT / "mid_cone.cpp"
    if (
        sha256(parent.read_bytes()).hexdigest()
        != "08a89218dbeb39c628421cfa3b60c3bc639bb41ece33e86bce73bde6aed31c91"
        or sha256(common.read_bytes()).hexdigest()
        != "ee4dfe86644cd6c3e0488fdd5c0ba5a77387760e785d81d51615e7d7f0bfc2fe"
    ):
        raise ValueError("Review the upstream cone")
    s = parent.read_text()
    for a, b in [
        ("l < 8;", "l < 24;"),
        ("800)", "2400)"),
        ("q(308)", "q(298)"),
        ("q(14)", "q(16)"),
        ("I M(i / 8., (i + 1) / 8.", "I M(i / 16., (i + 1) / 16."),
        ("b.d1.mag() < .16", "b.d1.mag() < .22"),
        ("j = -48; j < 48", "j = -40; j < 40"),
        ("q(230)", "q(220)"),
        ("qq.l <= .2 || j.l <= .4", "qq.l <= .05 || j.l <= .25"),
        ("pmin.l <= .10", "pmin.l <= .015"),
        ("I(0, dmax.h)", "I(q(27).l, dmax.h)"),
    ]:
        if s.count(a) != (2 if a == "800)" else 1):
            raise ValueError(a)
        s = s.replace(a, b)
    return s[:s.index("  state_test(30)")] + """
  state_test(36);
  Audit test{q(103),q(125),q(242),q(160),q(148),q(36),q(100)};
  return test.run() ? 0 : 1;
}
"""


def source(use_cone):
    s = tilted_strip.source()
    if sha256(s.encode()).hexdigest() != (
        "d4db449d4028bdb2dc3c27c38408b0f2defdafa5fbc62af1bac0c0929c5a6fb2"
    ):
        raise ValueError("Review the upstream flow")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    sub("tilt = -16.;", "tilt = -12.;")
    sub("a.m - 11. / 32", "a.m - 23. / 64")
    sub("j<20 || j>=26 || n<350 || n>=363", "j<16 || j>=20 || n<368 || n>=384")
    sub("(V-12*z).lo()>0", "(V-8*z).lo()>0")
    sub("i = 11; i < 22", "i = 10; i < 25")
    if use_cone:
        sub("if (c.d.hi() > .30 - 1e-9 || u.t < 3.)",
            "if (c.d.hi() > .36 - 1e-9 || c.d.lo() < .2700001 || u.t < 3.)")
        sub("E.mag() > 1.499999999", "E.mag() > 1.249999999")
        sub("return (cap <= 1.19999999 &&",
            "return (cap <= .99999999 && pass(.36,1.03,1.25,2.42,1.60)) ||\n"
            "           (cap <= 1.19999999 &&")
    return s


def tiles():
    for n in range(368, 376):
        for j in (17, 18, 16, 19):
            yield j, n


def audit(lines):
    pending = set(tiles())
    totals = [0] * 6
    deepest = 0
    for row in lines:
        j, n, cells, germs, steps, good, drops, cuts, depth = map(int, row.split())
        if (j, n) not in pending:
            raise ValueError(row)
        pending.remove((j, n))
        counts = [cells, germs, steps, good, drops, cuts]
        if (
            min(counts) < 0
            or cells < 15
            or cells != 2 * (good + drops + cuts) - 15
            or cells != germs + cuts
            or not 0 <= depth <= 61
        ):
            raise ValueError(row)
        totals = [x + y for x, y in zip(totals, counts)]
        deepest = max(deepest, depth)
    if pending:
        raise ValueError(f"Missing {len(pending)} tiles")
    print("PASS", len(list(tiles())), "tiles, cells germs steps good drops cuts depth")
    print(*totals, deepest)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=3)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--cone-only", action="store_true")
    args = ap.parse_args()
    margins()
    if args.audit:
        print("Tile counts only, no flow or cone integrations")
        audit(args.audit.read_text().splitlines())
        return
    with TemporaryDirectory(prefix="pc3461-bridge-") as root:
        folder = Path(root)
        if args.source:
            args.source.mkdir()
        exe = folder / "cone"
        cpp = (args.source or folder) / "cone.cpp"
        cpp.write_text(cone())
        if not args.source:
            run(["clang++", *FLAGS, "-I", ROOT, cpp, "-o", exe], check=True)
            run([exe], check=True)
            if args.cone_only:
                return
        binaries = [folder / name for name in ("early", "late")]
        for i, exe in enumerate(binaries):
            cpp = (args.source or folder) / (exe.name + ".cpp")
            cpp.write_text(source(i))
            if not args.source:
                compile_cpp(cpp, exe)
        if args.source:
            return

        def attempt(key):
            j, n = key
            p = binaries[n >= 370]
            res = run([p, "1", str(j), str(n)], text=True, stdout=-1)
            if res.returncode:
                raise RuntimeError(f"Unresolved tile {key}\n{res.stdout}")
            return record((0, 1, j, n), res.stdout).split(maxsplit=2)[2]

        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(attempt, tiles()))
        audit(lines)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
