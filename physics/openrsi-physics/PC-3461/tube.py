"""Replay the tilted volume cover for the intermediate-band proof."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from subprocess import run
from tempfile import TemporaryDirectory
import gap
from middle_flow import compile_cpp, read_counts
from pathlib import Path


def read(name):
    return Path(__file__).with_name(name).read_text()


def source():
    g = gap.source()
    if (
        sha256(g.encode()).hexdigest()
        != "121525310bc9e38455d35e6352920668cd05bbda0b320a311777337ddff57794"
    ):
        raise RuntimeError("The reference flow in INTERMEDIATE.md has changed")

    # Keep the flow coefficients and tail proof from gap.py. Replace
    # the state and variation pair with one degree-two polynomial model.
    def part(first, last):
        a = g.index(first)
        return g[a : g.index(last, a)]

    h = g[: g.index("// Fixed parameter coordinates")] + read("tube_flow.cpp")
    a = part("// Componentwise nonnegative", "struct AD {")
    a = a.replace("V c, e, d, y; FourCols a,l;", "V c,e,d; Cols a;")
    a = a.replace("z.y=u.y[i];", "").replace("out.y[i]=b.y;", "")
    a = (
        a.replace("j<4", "j<9")
        .replace("z.l[j]=u.l[j][i];", "")
        .replace("out.l[j][i]=b.l[j];", "")
    )
    a = a.replace("deg = 13", "deg = 15")
    h += a + read("tube_axis.cpp")
    a = part("  JT y[32]", "// Narrow the original coordinates")
    a = a.replace("  auto &[g, l, j] = init;", "")
    a = (
        a.replace("    u.y[i] = out.y;", "")
        .replace("      u.l[k][i] = out.l[k];", "")
        .replace("k < 4", "k < 9")
    )
    a = a.replace("  u.y = e.y;", "").replace("  u.l = e.l;", "")
    h += (
        a
        + part("// Conditional enclosures", "    restrictLinear(u, 1, 0, maxp);")
        + "    return;\n"
    )
    a = part("}\ndouble lowerAbs", "  bool cover(Input")
    a = (
        a[: a.index("      double amp =")]
        + """      Box u=start(j,dir,16,.25);\n"""
        + a[a.index("      ok = solve(u, c);") :]
    )

    h += a
    return h + read("tube.cpp")


def tiles():
    return [(i, j) for j in range(48, 67) for i in range(10, 40)]


def report(results, items):
    if len(results) != len(items) or set(results) != set(items) or not items:
        raise RuntimeError("Incomplete cover")
    for tile, r in results.items():
        leaves = r["good"] + r["exclusions"] + r["cut"]
        if min(r.values()) < 0 or r["failed"] or r["cells"] != 2 * leaves - 1:
            raise RuntimeError(f"Inconsistent subdivision counts at {tile}")
    total = sum(results.values(), Counter())
    if total["failed"]:
        raise RuntimeError("Unresolved boxes")
    print(
        "PASS",
        len(results),
        "tiles",
        total["cells"],
        "nodes",
        (total["cells"] + len(results)) // 2,
        "leaves",
        total["steps"],
        "steps",
        max(row["depth"] for row in results.values()),
        "max depth",
    )


def audit(path, items):
    """Check coverage and tree sizes in an execution log without integrating."""
    results = {}
    n = len(items[0])
    for line in path.read_text().splitlines():
        fields = line.split()
        tile = tuple(map(int, fields[:n]))
        if tile in results or int(fields[n]) != 0:
            raise RuntimeError(f"Duplicate or failed tile {tile}")
        results[tile] = read_counts(" ".join(fields[n + 1 :]))
    report(results, items)


def main(description, generate, items):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=description)
    parser.add_argument("--jobs", type=int, default=8)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--source", type=Path, help="write the generated C++ for inspection and exit"
    )
    mode.add_argument(
        "--audit", type=Path, help="check a saved log only, without integrating"
    )
    mode.add_argument(
        "--record", type=Path, help="save the new per-tile counts to a fresh file"
    )
    args = parser.parse_args()
    if args.audit:
        print("Log audit only")
        audit(args.audit, items)
        return
    s = generate()
    if args.source:
        with args.source.open("x") as f:
            f.write(s)
        return
    with TemporaryDirectory(prefix="pc3461-tube-") as tmp:
        path = Path(tmp) / "tube.cpp"
        binary = path.with_suffix("")
        path.write_text(s)
        compile_cpp(path, binary)

        def check(tile):
            r = run([binary, *map(str, tile)], text=True, stdout=-1)
            if r.returncode:
                raise RuntimeError(
                    f"Unresolved tile {tile} (exit {r.returncode})\n{r.stdout}"
                )
            return " ".join([*map(str, tile), "0", r.stdout.strip()])

        with ThreadPoolExecutor(args.jobs) as pool:
            log = "\n".join(pool.map(check, items)) + "\n"
        path = args.record or (Path(tmp) / "results.txt")
        with path.open("x") as f:
            f.write(log)
        audit(path, items)


if __name__ == "__main__":
    main(__doc__, source, tiles())
