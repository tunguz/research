"""Interval proof for the compact covers in COMPACT_FLOW.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import uniform_flow
from middle_flow import compile_cpp
from tube import read


def source(extra=0):
    s = uniform_flow.source()
    if (
        sha256(s.encode()).hexdigest()
        != "f28d35374f773def81648c2067bca37e1d166daa3b16928d2b3c7b155ea8d9e1"
    ):
        raise RuntimeError("The solver in UNIFORM_FLOW.md has changed")
    s = s[: s.index("struct Test {")] + read("compact_flow.cpp")

    def change(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise RuntimeError(old)
        s = s.replace(old, new)

    change("I logarithm(I);", "I logarithm(I);\n" + read("compact_shear.cpp").rstrip())
    change("int dir, int N, double cut) {", "int dir, int N, double cut, Shear sh) {")
    change("auto [X, S, m] = in;", "auto [X, S, m] = in;\n  X=sh.eval(in);")
    change("u.slope=X*B/(t*V);", "u.slope=X*B/(t*V)-sh.a;")
    change("u.h = {X.r, S.r, m.r};", "u.h={in.X.r, S.r, m.r};")
    change("power(u, X, k, 1, 0, 0)", "power(u, X, k, 1, sh.a, sh.b)")
    if extra == 1:
        change("i = 7; i < ((j >= 100 && j < 108) ? 64 : 96)", "i = 6; i < 8")
        change("side ? 104", "side ? 102")
        # In this auxiliary cover there is no shear. Both lower endpoints
        # are exact dyadic numbers. These points are in the main cover.
        change(
            "P.lo() > 2)",
            "P.lo()>2.75 || (t.x-t.r>=.125 && X.x-X.r>=.4375 && P.hi()<2))",
        )
    elif extra in (2, 3, 4, 5):
        # Fixed-direction derivative on the additional low-|c| bands.
        lo = 3 if extra == 2 else 4
        hi = lo + 1
        change("(V - 2 * z).hi() < 0", f"(V-{lo}*z).hi()<0 || (V-{hi}*z).lo()>0")
        change(
            "i = 7; i < ((j >= 100 && j < 108) ? 64 : 96)",
            f"i = 6; i < {(64, 86, 32, 86)[extra - 2]}",
        )
        if extra >= 3:
            change("side ? 104", "side ? 102")
            if extra == 5:
                change("++restarts > 90000", "++restarts > 160000")
                change(
                    "X.x > 1.25 && z.x > .10 &&\n        dist * std::sqrt(z.x) > 2.4",
                    "X.x>.45 && z.x>.1 && dist*std::sqrt(z.x)>(X.x>1.25?2.4:1.65)",
                )
            else:
                change("++restarts > 90000", "++restarts > 24000")
        start = s.index("      I h = t * t * t;")
        end = s.index("    }\n    if (test(a, Pars", start)
        s = (
            s[:start]
            + """      I h=t3;
      if((2*(1-g*rt)*(P-g*h)-D*h).hi()<0 ||
         ((rt-g).lo()>0 && (2*(rt-g)*(P*h-g)-D*rt).lo()>0) || P.lo()>2.75){
        ++cut;
        return true;
      }
"""
            + s[end:]
        )
    elif extra != 0:
        raise ValueError(extra)
    return s


def tiles():
    return [
        (extra, j, n)
        for extra in range(6)
        for j in list(range(7, 12)) + list(range(104 if extra in (0, 2) else 102, 124))
        for n in range(
            *[(85, 128), (85, 128), (85, 128), (114, 120), (120, 128), (85, 114)][extra]
        )
    ]


def audit(lines):
    jobs = tiles()
    expected = set(jobs)
    names = "cells depth failed good exclusions cut germs steps".split()
    results = {}
    for line in lines:
        fields = line.split()
        tile = tuple(map(int, fields[:3]))
        if (
            len(fields) != 20
            or fields[3] != "0"
            or fields[4::2] != names
            or tile not in expected
            or tile in results
        ):
            raise ValueError(line)
        side, j, _ = tile
        r = Counter(dict(zip(names, map(int, fields[5::2]))))
        roots = [57 if 104 <= j < 108 else 89, 2, 58, 80, 26, 80][side]
        if (
            min(r.values()) < 0
            or r["depth"] > 61
            or r["failed"]
            or r["cells"] < roots
            or r["cells"] != 2 * (r["good"] + r["cut"] + r["exclusions"]) - roots
            or r["cells"] != r["germs"] + r["cut"]
        ):
            raise ValueError(line)
        results[tile] = r
    if set(results) != set(jobs) or len(results) != len(jobs):
        raise ValueError("Incomplete cover")
    for side, label in enumerate(
        ["main", "supplement", "four", "five-middle", "five-upper", "five-lower"]
    ):
        rows = [r for (i, _, _), r in results.items() if i == side]
        total = sum(rows, Counter())
        print(
            "PASS",
            label,
            len(rows),
            "tiles",
            total["cells"],
            "nodes",
            total["good"] + total["cut"] + total["exclusions"],
            "leaves",
            total["steps"],
            "steps",
            max(r["depth"] for r in rows),
            "max depth",
        )
        print(
            "Decisions",
            total["good"],
            "transverse",
            total["exclusions"],
            "flow exclusions",
            total["cut"],
            "input cuts",
        )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--source", type=Path, help="fresh directory for all translation units"
    )
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    args = parser.parse_args()
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines())
        return
    if args.source:
        args.source.mkdir()
        for i in range(6):
            (args.source / f"flow{i}.cpp").write_text(source(i))
        return
    with TemporaryDirectory(prefix="pc3461-compact-") as tmp:
        binaries = [Path(tmp) / f"flow{i}" for i in range(6)]
        for i, binary in enumerate(binaries):
            path = binary.with_suffix(".cpp")
            path.write_text(source(i))
            compile_cpp(path, binary)

        def check(tile):
            extra, j, n = tile
            # All tests must request the unconstrained incoming test.
            r = run([binaries[extra], "1", str(j), str(n)], text=True, stdout=-1)
            if r.returncode:
                raise RuntimeError(
                    f"Unresolved tile {tile} (exit {r.returncode})\n{r.stdout}"
                )
            return " ".join([*map(str, tile), "0", r.stdout.strip()])

        jobs = tiles()
        # Put costly boundary tiles early. Log order is independent of scheduling.
        order = sorted(jobs, key=lambda k: (k[0], k[2] < 120 or k[1] > 106, k[2] > 96))
        with ThreadPoolExecutor(args.jobs) as pool:
            results = dict(zip(order, pool.map(check, order)))
        lines = [results[k] for k in jobs]
        audit(lines)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
