"""Replay the all-angle projected tests in UNIFORM_FLOW.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import tube
from middle_flow import compile_cpp


def source():
    # Retain the degree-two input models and the two tail enclosures.
    s = tube.source()
    if (
        sha256(s.encode()).hexdigest()
        != "bc147e1a51be3b08f27647a59e9d5657d0edd2bbeac743ff627126d9688a41c8"
    ):
        raise RuntimeError("The reference flow in TUBE.md has changed")
    s = s[: s.index("// Tight enclosure of the affine value")]
    s = s.replace("constexpr double tilt = -2.125;", "constexpr double tilt = 0.;")
    s = s.replace("deg = 15", "deg = 12").replace("0x1p-39", "0x1p-44")
    s = s.replace("I direction(I X, I t, I m);", "I logarithm(I);")
    s = s.replace(
        "u.slope = X * direction(X, t, m) / t;",
        """I V=-logarithm(t), B=-logarithm(X)+I(.03125,.03125)*sq(V);
  u.slope=X*B/(t*V);""",
    )
    s = s.replace("if (u.w[0] > 1.e5)", "if (u.w[0] > 1.e9)")

    # Global deficit bound, then the two interchangeable constraints for U.
    s = s.replace("1 + 4 * t", "1 + .5 * t")
    s = s.replace("if (maxp < 0)", "if (maxp < p.lo())")
    s = s.replace(
        "bool cone(const Box &u, const Pars &c) {",
        "I centered(const Box&,const Pars&,int);\nbool cone(const Box &u, const Pars &c) {",
    )
    s = s.replace("if (r.lo() < .08", "if (r.lo() < .001")
    s = s.replace(
        "I U = logRatio(c.J0 * c.L0 / (l * j));",
        "I U = c.m.hi()>.47 ? 3*logRatio(G/c.m)+logRatio(l/c.L0) : -centered(u,c,2)-centered(u,c,4);",
    )
    s = s.replace("I W = logRatio(l / c.L0);", "I W = centered(u,c,2);")
    s = s.replace(
        "I dU = -dj / j - dl / l;", "I dU = c.m.hi()>.47 ? 3*Gt/G+dl/l : -dj/j-dl/l;"
    )
    return s + tube.read("uniform_flow.cpp")


def tiles():
    inner = list(range(-5, 12)) + list(range(111, 124))
    outer = list(range(7, 12)) + list(range(104, 124))
    jobs = [
        (side, j, n)
        for side, indices in enumerate([inner, outer])
        for n in range(85, 128)
        for j in indices
    ]
    return sorted(
        jobs, key=lambda p: (p != (1, 8, 85), p[2] not in (127, 85, 86), p[1] < 6, p)
    )


def audit(lines, jobs):
    names = "cells depth failed good exclusions cut germs steps".split()
    results = {}
    for line in lines:
        fields = line.split()
        tile = tuple(map(int, fields[:3]))
        if (
            len(fields) != 20
            or fields[3] != "0"
            or fields[4::2] != names
            or tile in results
        ):
            raise ValueError(line)
        r = Counter(dict(zip(names, map(int, fields[5::2]))))
        roots = 132 if tile[0] else 80
        if (
            min(r.values()) < 0
            or r["failed"]
            or r["cells"] < roots
            or r["cells"] != 2 * (r["good"] + r["cut"] + r["exclusions"]) - roots
        ):
            raise ValueError(line)
        results[tile] = r
    if set(results) != set(jobs) or len(results) != len(jobs):
        raise ValueError("Incomplete cover")
    for side in (0, 1):
        rows = [r for (i, _, _), r in results.items() if i == side]
        total = sum(rows, Counter())
        print(
            "PASS",
            ("volume", "direction")[side],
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


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    args = parser.parse_args()
    jobs = tiles()
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), jobs)
        return
    if args.source:
        with args.source.open("x") as f:
            f.write(source())
        return
    with TemporaryDirectory(prefix="pc3461-uniform-") as tmp:
        path = Path(tmp) / "flow.cpp"
        binary = path.with_suffix("")
        path.write_text(source())
        compile_cpp(path, binary)

        def check(tile):
            r = run([binary, *map(str, tile)], text=True, stdout=-1)
            if r.returncode:
                raise RuntimeError(
                    f"Unresolved tile {tile} (exit {r.returncode})\n{r.stdout}"
                )
            return " ".join([*map(str, tile), "0", r.stdout.strip()])

        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(check, jobs))
        audit(lines, jobs)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
