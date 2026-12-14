"""Reproduce the closed grids in FIFTEEN_SMALL_X.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import fourteen_small_x
from fourteen_small_x import VARIANTS, solver
from jet_768 import DIGESTS
from middle_flow import compile_cpp
from ten_band import A, K
from thirteen_small_x import exp_bounds

# First angular panel, exclusive stop, first pressure bin,
# g and D bin counts, number of boxes after the exact screen.
GRIDS = {
    "join": (503, 504, 1, 2, 3, 30),
    "axis": (504, 512, 1, 2, 5, 68),
    "low": (506, 512, 1, 2, 3, 43),
    "floor": (500, 508, 8, 1, 3, 32),
}


def t_double(m):
    return (1 - m) * (1 - 2 * m) ** 2 / (2 * m**3)


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    a, b, c, d, e = (Q(n, 1024) for n in (500, 504, 505, 506, 508))
    assert (a, b, c, d, e) == tuple(
        map(Q, (".48828125", ".4921875", ".4931640625", ".494140625", ".49609375"))
    )
    assert Q(".00009") > Q(81, 2**32) > Q(1, 2**48)
    assert exp_bounds(Q(5))[0] ** 2 * Q(".00009") > 1
    # Join grid.
    j = Q(503, 1024)
    assert j == Q(".4912109375")
    assert Q(".003841") < K(b) < K(j) < Q(".004319")
    assert Q(".0010391") < 2 * t_double(b) < Q(1, 768) < 2 * t_double(j)
    assert Q(3, 4) ** 2 / 768 < Q(2, 64) ** 2
    # Axis grid and the short double-end overlap.
    assert K(b) < Q(".003844")
    assert 1 / exp_bounds(7 * (3 * b - 1))[0] ** 2 < Q(".001269")
    assert Q(3, 4) ** 2 * Q(".00127") < Q(2, 64) ** 2
    assert (Q(3, 4) * (1 - 2 * b)) ** 2 * 2048 < Q(5, 8) ** 2
    assert Q(1, 2048) == Q(".00048828125")
    assert Q(1, 2048) < Q(1, 1800) < 2 * t_double(c)
    assert exp_bounds(Q(15, 4))[1] ** 2 < 2048
    assert exp_bounds(15 * (3 * c - 1) / 2)[1] ** 2 < 1800
    # Low grid.
    assert 2 * t_double(d) > Q(1, 2048)
    assert K(d) < Q(".002899")
    assert Q(1, 8192) == Q(".0001220703125") > Q(".00009")
    assert Q(1, 32) == 8 * Q(1, 2) ** 8 == Q(2, 9) * Q(3, 8) ** 2
    assert 2 * t_double(Q(509, 1024)) > Q(1, 8192)
    assert exp_bounds(Q(9, 2))[1] ** 2 < 8192
    # Floor grid.
    assert K(a) < Q(".005719") and K(e) > Q(".001931")
    assert 24 * K(e) ** 2 > Q(".0000901")
    assert Q(".00016") < Q(1, 64) ** 2
    assert 96 * A(a) * Q(3, 8) ** 2 > 1
    print("PASS exact angular, volume and jet bounds", flush=True)


def panel(part, n):
    left, r = Q(n, 1024), Q(n + 1, 1024)
    if part == "join":
        low, high = 2 * A(left) * t_double(r), A(r) / 768
        assert Q(".0001251") < low < high < Q(".0001579")
    elif part == "axis":
        low, high = A(left) / 2048, A(r) / exp_bounds(7 * (3 * left - 1))[0] ** 2
        assert Q(".000059") < low < high < Q(".000159")
    elif part == "low":
        low, high = A(left) / 8192, A(r) / 2048
        assert Q(".0000141") < low < high < Q(".0000619")
    elif part == "floor":
        low = 24 * A(left) * K(r) ** 2
        high = A(r) / (768 if n < 504 else 2048)
        assert Q(".0000101") < low and high < Q(".000159")
    else:
        raise ValueError(part)
    return low, high


REFINED = (15, 16)


def tiles(part):
    start, stop, first, ni, nj, count = GRIDS[part]
    rows = set()
    for n in range(start, stop):
        left, r = Q(n, 1024), Q(n + 1, 1024)
        low_k, high_k = K(r), K(left)
        low, high = panel(part, n)
        if high < low:
            continue
        for a in range(first, 22):
            p, P = max(Q(a, 8), Q(2, 9)), Q(a + 1, 8)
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
                    if part in ("low", "join") and p * d * d > 8 * r**6 * (1 - r) ** 2:
                        continue
                    if part == "floor" and 96 * A(left) * p * d * d >= 1:
                        continue
                    rows.add((part, a, i, j))
    assert len(rows) == count
    if part == "low":
        for a in REFINED:
            rows.remove(("low", a, 0, 0))
            for i in range(16):
                g, G = Q(i, 1024), Q(i + 1, 1024)
                if g * g * Q(a, 8) > Q(".000062") or G * G * Q(a + 1, 8) < Q(".000014"):
                    continue
                for j in range(16):
                    rows.add(("low", a, i, j))
        assert len(rows) == count + 63 * len(REFINED)
    return sorted(rows)


def adjoint(source):
    block = Path(__file__).with_name("adjoint_start.cpp").read_text()
    if sha256(block.encode()).hexdigest() != (
        "2eb1d3d58fe693d1b65143a8f15f1e798fa73e6a0cc42074bcad9d9ca66aa247"
    ):
        raise ValueError("Review the adjoint series")
    begin = source.index("  auto mul = ", source.index("  R.grow(W, wtW);"))
    end = source.index("  for (int i = 0; i < 5; i++) {", begin)
    return source[:begin] + block + source[end:]


def source(part, variant):
    s = fourteen_small_x.source(variant)
    if sha256(s.encode()).hexdigest() != DIGESTS[variant]:
        raise ValueError("Review the parent jet solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    if part == "join":
        bracket = "double l=.4912109375,r=.4921875;"
        k = "K.lo()>.00432 || K.hi()<.00384"
        top, bottom = ".000158", ".000125"
        screen = (
            "(768*t).lo()>1 || t.hi()<.001039 || (P*D*D-8*sq(r*r*r)*sq(1-r)).lo()>0"
        )
    elif part == "axis":
        bracket, k = "double l=.4921875,r=.5;", "K.lo()>.003845"
        top, bottom = ".00016", ".000058"
        screen = (
            "t.lo()>.00127 || t.hi()<.00048828125 || "
            "(r.hi()<.4931640625 && P.hi()<.5 && (1800*t).hi()<1)"
        )
    elif part == "low":
        bracket, k = "double l=.494140625,r=.5;", "K.lo()>.00290"
        top, bottom = ".000062", ".000014"
        screen = (
            "t.lo()>.00048828125 || t.hi()<.0001220703125 || "
            "(P*D*D-8*sq(r*r*r)*sq(1-r)).lo()>0"
        )
    elif part == "floor":
        bracket = "double l=.48828125,r=.49609375;"
        k = "K.lo()>.00572 || K.hi()<.00193"
        top, bottom = ".00016", ".00001"
        screen = (
            "(768*t).lo()>1 || t.hi()<.00009 || "
            "(l.lo()>.4921875 && t.lo()>.00048828125) || "
            "P.hi()<1 || (96*A*P*D*D).lo()>1"
        )
    else:
        raise ValueError(part)
    sub("K.lo()>.00572", k)
    sub(
        "(G*G*P).lo()>.00030 || (G*G*P).hi()<.00010",
        f"(G*G*P).lo()>{top} || (G*G*P).hi()<{bottom}",
    )
    sub("double l=.48828125,r=.5;", bracket)
    sub("t.lo()>.00238 || t.hi()<.00091", screen)
    basic = part in ("axis", "join")
    sub("t.lo() > .0005", "t.lo() > .00025" if basic else "t.lo() > .00005")
    sub("((V-14*z).lo()>0 && (680*t).hi()<1) || (V-13*z).hi()<0", "(V-14*z).hi()<0")
    return s if basic else adjoint(s)


def refined():
    s = source("low", "med")
    s = s.replace(
        "if (n<0 || n>21 || i<0 || i>21 || j<0 || j>=16)",
        "if (n<15 || n>17 || i<0 || i>15 || j<0 || j>=16)",
    )
    s = s.replace("  double d=1./64;", "  double d=1./1024;")
    s = s.replace("I((j+.5)/8,1./16)", "I((j+.5)/128,1./256)")
    if (
        sha256(s.encode()).hexdigest()
        != "e770abdcdc2beab842a2a3afa20d96e3bdac254e686cabb750c7f7c948b0f7f7"
    ):
        raise ValueError("Review the refinement")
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
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=5)
    p.add_argument("--part", choices=GRIDS)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument(
        "--sample", type=Path, help="Check a full record and replay one tile per solver"
    )
    args = p.parse_args()
    margins()
    if args.sample and args.part:
        p.error("Use --sample on the full grid")
    parts = [args.part] if args.part else list(GRIDS)
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-fifteen-") as t:
        folder = Path(t)
        if args.source:
            args.source.mkdir()
        for part in parts:
            tags = list(VARIANTS) + (["fine"] if part == "low" else [])
            for tag in tags:
                name = part + tag
                cpp = (args.source or folder) / (name + ".cpp")
                cpp.write_text(refined() if tag == "fine" else source(part, tag))
                if not args.source:
                    compile_cpp(cpp, folder / name)
        if args.source:
            return

        def variant(key):
            part, *coords = key
            fine = part == "low" and coords[0] in REFINED and coords[1] >= 2
            name = part + ("fine" if fine else solver(coords))
            return name

        def attempt(key):
            name = variant(key)
            part, *coords = key
            cmd = [folder / name, *map(str, coords)]
            proc = run(cmd, text=True, stdout=-1)
            if proc.returncode or proc.stdout.split()[:4] != [
                "PASS",
                *map(str, coords),
            ]:
                raise RuntimeError(f"Unresolved {key}\n{proc.stdout}")
            return part + " " + proc.stdout.strip()

        keys = [key for part in parts for key in tiles(part)]
        if args.sample:
            saved = args.sample.read_text().splitlines()
            audit(saved, parts)
            rows = {}
            for row in saved:
                part, _, *fields = row.split()
                rows[(part, *map(int, fields[:3]))] = row
            chosen = {}
            for k in sorted(keys, key=lambda k: abs(int(rows[k].split()[-5]) - 150000)):
                chosen.setdefault(variant(k), k)
            keys = list(chosen.values())
        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(attempt, keys))
        if args.sample:
            for k, line in zip(keys, lines):
                if rows[k] != line:
                    raise ValueError((k, line, rows[k]))
                print("PASS sample", variant(k), line)
            return
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
