"""Reproduce the closed jet covers in THIRTEEN_SMALL_X.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import eleven_small_x
import eleventh_flow
from middle_flow import compile_cpp
from ten_band import A, K

# Angular panel indices (exclusive stop), first P bin, g and D bin counts.
GRIDS = {
    "corner": (476, 488, 8, 3, 4),
    "band": (488, 512, 1, 5, 6),
    "extra": (488, 500, 1, 4, 5),
    "floor": (476, 500, 8, 2, 3),
    "end": (496, 512, 1, 4, 5),
}


def exp_bounds(x):
    assert 0 <= x <= 6
    s = sum(x**i / factorial(i) for i in range(32))
    return s, s + x**32 / factorial(32) / (1 - x / 33)


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    m0, m1, m2, m3 = [Q(n, 1024) for n in (476, 488, 492, 500)]
    assert (m0, m1, m2, m3) == tuple(
        map(Q, (".46484375", ".4765625", ".48046875", ".48828125"))
    )
    assert 2 * m0 * (1 - m0) > Q(11, 16) ** 2
    assert (
        Q(".005701")
        < K(m3)
        < Q(".011101")
        < K(m1)
        < Q(".011129")
        < K(m0)
        < Q(".016189")
    )
    assert Q(".000781") < 24 * K(m3) ** 2 < Q(1, 680) < Q(1, 256)
    assert Q(".00078") > Q(81, 2**32) > Q(1, 2**48)
    assert exp_bounds(Q(11, 2))[1] < 256 < exp_bounds(12 * (3 * m3 - 1))[0]
    assert exp_bounds(Q(8, 2))[0] ** 2 * Q(".00078") > 1
    # Corner.
    assert 1 / exp_bounds(11 * (3 * m0 - 1))[0] < Q(".01309")
    assert Q(".00151") < Q(3, 64) ** 2
    assert K(m0) ** 2 < 4 * (A(m0) / 256) * Q(4, 8) ** 2
    # Band.
    assert 1 / exp_bounds(11 * (3 * m1 - 1))[0] < Q(".00889")
    assert 1 / exp_bounds(Q(6))[1] > Q(".002471")
    assert Q(3, 4) ** 2 * Q(".0089") < Q(5, 64) ** 2
    assert (Q(3, 4) * (1 - 2 * m1)) ** 2 < Q(6, 8) ** 2 * Q(".00247")
    # Extra.
    assert 1 / exp_bounds(12 * (3 * m1 - 1))[0] < Q(".00579")
    assert Q(3, 4) ** 2 * Q(".0058") < Q(4, 64) ** 2
    assert Q(3, 4) * (1 - 2 * m1) * 16 < Q(5, 8)
    # Floor.
    assert Q(".00049") < Q(2, 64) ** 2
    assert 96 * A(m0) * Q(3, 8) ** 2 > 1
    # End.
    m4 = Q(496, 1024)
    assert m4 == Q(".484375") and K(m4) < Q(".007559")
    assert 1 / exp_bounds(12 * (3 * m4 - 1))[0] < Q(".004359")
    assert 1 / exp_bounds(Q(13, 4))[1] ** 2 > Q(".001501")
    assert Q(3, 4) ** 2 * Q(".00436") < Q(4, 64) ** 2
    assert (Q(3, 4) * (1 - 2 * m4)) ** 2 < Q(5, 8) ** 2 * Q(".0015")
    print("PASS exact angular and jet bounds", flush=True)


def panel(part, n):
    left, right = Q(n, 1024), Q(n + 1, 1024)
    p0 = Q(1) if part in ("corner", "floor") else Q(2, 9)
    if part == "end":
        low = A(left) / exp_bounds(13 * (3 * right - 1) / 2)[1] ** 2
        high = A(right) / exp_bounds(12 * (3 * left - 1))[0]
        assert low > Q(".000171") and high < Q(".000549")
    elif part == "floor":
        low = A(left) * 24 * K(right) ** 2
        high = A(right) / 256
        assert low > Q(".000081") and high < Q(".000489")
    elif part == "extra":
        if n < 492:
            p0 = Q(1, 2)
        low = A(left) / 256
        high = A(right) / exp_bounds(12 * (3 * left - 1))[0]
        assert low > Q(".000441") and high < Q(".000689")
    else:
        low = (
            A(left) / 256
            if part == "corner"
            else A(left) / exp_bounds(12 * (3 * right - 1))[1]
        )
        high = A(right) / exp_bounds(11 * (3 * left - 1))[0]
        assert low > Q(".000271") and high < Q(".001509")
    return p0, low, high


def tiles(part):
    start, stop, first, ni, nj = GRIDS[part]
    rows = set()
    for n in range(start, stop):
        left, right = Q(n, 1024), Q(n + 1, 1024)
        low_k, high_k = K(right), K(left)
        min_p, low, high = panel(part, n)
        if high < low:
            continue
        for a in range(first, 22):
            p, P = max(Q(a, 8), min_p), Q(a + 1, 8)
            if p > P:
                continue
            for i in range(ni):
                g, G = Q(i, 64), Q(i + 1, 64)
                if g * g * p > high or G * G * P < low:
                    continue
                for j in range(nj):
                    d, D = Q(j, 8), Q(j + 1, 8)
                    if 2 * g * p * d > high_k or 2 * G * P * D < low_k:
                        continue
                    if (
                        4 * p * low * d * d > high_k**2
                        or 4 * P * high * D * D < low_k**2
                    ):
                        continue
                    if part == "floor" and 96 * A(left) * p * d * d >= 1:
                        continue
                    rows.add((part, a, i, j))
    assert (
        len(rows)
        == {"corner": 51, "band": 96, "extra": 68, "floor": 49, "end": 81}[part]
    )
    return sorted(rows)


def source(part, long_step):
    s = eleven_small_x.source()
    if sha256(s.encode()).hexdigest() != (
        "5ac85257850b6ef09a6031c7925594ff63b7a0f4ccdce0f03cded44a84f013ef"
    ):
        raise ValueError("Review the upstream jet solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if part == "corner":
        bounds = (
            "K.lo()>.01619 || K.hi()<.0111",
            ".00151",
            ".00027",
            ".46484375",
            ".4765625",
            "t.lo()>.0131 || t.hi()<.00390625 || P.hi()<1",
            ".001",
            "(V-11*z).hi()<0",
        )
    elif part == "band":
        bounds = (
            "K.lo()>.01113",
            ".00151",
            ".00027",
            ".4765625",
            ".5",
            "t.lo()>.0089 || t.hi()<.00247 || (9*P).hi()<2.",
            ".001",
            "(V-12*z).lo()>0 || (V-11*z).hi()<0",
        )
    elif part == "extra":
        bounds = (
            "K.lo()>.01113 || K.hi()<.0057",
            ".00069",
            ".00044",
            ".4765625",
            ".48828125",
            "t.lo()>.0058 || t.hi()<.00390625 || (9*P).hi()<2. || (r.hi()<.48046875 && P.hi()<.5)",
            ".001",
            "(V-12*z).hi()<0",
        )
    elif part == "end":
        bounds = (
            "K.lo()>.00756",
            ".00055",
            ".00017",
            ".484375",
            ".5",
            "t.lo()>.00436 || t.hi()<.0015 || (9*P).hi()<2.",
            ".0005",
            "(V-13*z).lo()>0 || (V-12*z).hi()<0",
        )
    elif part == "floor":
        bounds = (
            "K.lo()>.01619 || K.hi()<.0057",
            ".00049",
            ".00008",
            ".46484375",
            ".48828125",
            "t.lo()>.00390625 || t.hi()<.00078 || P.hi()<1 || (96*A*P*D*D).lo()>1",
            ".0005",
            "(V-11*z).hi()<0",
        )
    else:
        raise ValueError(part)
    angular, top, bottom, left, right, screen, minimum, zone = bounds
    sub("K.lo()>.01454", angular)
    sub(
        "(G*G*P).lo()>.00216 || (G*G*P).hi()<.00044",
        f"(G*G*P).lo()>{top} || (G*G*P).hi()<{bottom}",
    )
    sub("double l=.46875,r=.5;", f"double l={left},r={right};")
    sub("t.lo()>.018 || t.hi()<.004 || (2.25*P-2*l*(1-l)).hi()<0", screen)
    sub("t.lo() > .003 && P.lo() > .003", f"t.lo() > {minimum} && P.lo() > .003")
    sub("(V-11*z).lo()>0 ||\n         (V-10*z).hi()<0", zone)
    jet = s
    s = eleventh_flow.source(4)
    if sha256(s.encode()).hexdigest() != (
        "b8ace822a2e51efda429881c20f69c76405659ad4885181263ee218bf0b22df4"
    ):
        raise ValueError("Review the upstream incoming test")
    sub("if(M.hi()>Mx)return false;", "if(M.hi()>Mx && M.hi()>.269999)return false;")
    sub(
        "if(P.hi()>Px || E.mag()>Ex || R.hi()>Rx)return false;",
        """if(c.d.lo()>.62000001 && c.d.hi()<.65999999 && M.hi()<=.269999 && R.hi()<=0){K=1.;C=.98;A0=1.61;Ac=.98;Ar=.47;upw=.83;lw=.14;}
     else if(c.d.lo()>.62000001 && c.d.hi()<.67999999 && M.hi()<=.199999 && R.hi()<=0){K=.93;C=.89;A0=1.50;Ac=.85;Ar=.46;upw=.80;lw=.13;}
     else if(c.d.lo()>.62000001 && c.d.hi()<.70999999 && M.hi()<=.139999 && R.hi()<=0){K=.90;C=.78;A0=1.39;Ac=.78;Ar=.46;upw=.75;lw=.12;}
     else if(M.hi()>Mx || P.hi()>Px || E.mag()>Ex || R.hi()>Rx)return false;""",
    )
    cone = s[s.index("// Early cone") : s.index("struct Test {")]
    s = jet
    sub("struct Test {", cone + "struct Test {")
    sub("I W=centered(u,c,2)", "I W=logRatio(l/c.L0)")
    sub("I U=-W-centered(u,c,4);", "I U=3*logRatio(g/c.m)+W;")
    sub("if (cone(u, c)) {", "if (beforeTurn(u,c) || cone(u, c)) {")
    sub("lev > 54 || ++restarts > 320000", "lev > 54 || ++restarts > 1200000")
    sub(
        "start(j, t, 18, .125, sh)",
        "start(j, t, 20, .375, sh)" if long_step else "start(j, t, 24, .25, sh)",
    )
    return s


def audit(lines, parts):
    expected = {key for part in parts for key in tiles(part)}
    totals = {part: [0] * 7 for part in parts}
    levels = {part: 0 for part in parts}
    for line in lines:
        part, status, *fields = line.split()
        *coords, nodes, germs, work, good, drops, cuts, depth = map(int, fields)
        key = (part, *coords)
        if status != "PASS" or key not in expected:
            raise ValueError(line)
        expected.remove(key)
        counts = (1, nodes, germs, work, good, drops, cuts)
        if (
            min(counts) < 0
            or not 0 <= depth <= 55
            or nodes != 2 * (good + drops + cuts) - 1
            or not good + drops <= germs <= nodes - cuts
        ):
            raise ValueError(line)
        totals[part] = [x + y for x, y in zip(totals[part], counts)]
        levels[part] = max(levels[part], depth)
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    print("Tiles, nodes, axis attempts, steps, tangent tests, exclusions, cuts, depth")
    for part in parts:
        print("PASS", part, *totals[part], levels[part])
    print("Total", *map(sum, zip(*totals.values())), max(levels.values()))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=5)
    p.add_argument("--part", choices=GRIDS)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    args = p.parse_args()
    margins()
    parts = [args.part] if args.part else list(GRIDS)
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-thirteen-") as t:
        folder = Path(t)
        if args.source:
            args.source.mkdir()
        for part in parts:
            for tag in ("early", "mid"):
                name = part + tag
                cpp = (args.source or folder) / (name + ".cpp")
                cpp.write_text(source(part, tag == "early"))
                if not args.source:
                    compile_cpp(cpp, folder / name)
        if args.source:
            return

        def attempt(key):
            part, *coords = key
            name = part + ("early" if coords[0] <= 9 else "mid")
            cmd = [folder / name, *map(str, coords)]
            proc = run(cmd, text=True, stdout=-1)
            if proc.returncode or proc.stdout.split()[:4] != [
                "PASS",
                *map(str, coords),
            ]:
                raise RuntimeError(f"Unresolved {key}\n{proc.stdout}")
            return part + " " + proc.stdout.strip()

        keys = [key for part in parts for key in tiles(part)]
        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(attempt, keys))
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
