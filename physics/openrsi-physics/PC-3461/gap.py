"""Replay the fixed-volume and fixed-direction cover in INTERMEDIATE.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import middle_flow as core

HERE = Path(__file__).resolve().parent


def read(p):
    return (HERE / p).read_text()


def source():
    base = core.source()

    def part(start, stop):
        a = base.index(start)
        return base[a : base.index(stop, a)]

    s = base[: base.index("struct Box {")] + read("gap_flow.cpp")
    flow = part("// Componentwise nonnegative", "Box enclose(")
    flow = flow.replace("V c, e, d;", "V c, e, d, y; FourCols a,l;")
    flow = flow.replace("End advance(", "End rawstep(")
    flow = flow.replace(
        "z.bounds(u.r, u.s);",
        """z.y=u.y[i];
    for(int j=0;j<4;j++){z.a[j]=u.a[j][i];z.l[j]=u.l[j][i];}
    z.bounds(u);""",
    )
    flow = flow.replace(
        "out.c[i] = b.x;",
        """out.c[i]=b.x;out.y[i]=b.y;
    for(int j=0;j<4;j++){out.a[j][i]=b.a[j];out.l[j][i]=b.l[j];}""",
    )
    flow = flow.replace("if (l < (i<=2?.24:.7))", "if (l < .8)")
    s += (
        flow
        + part("struct AD {", "struct Drop{};")
        + read("gap_axis.cpp")
        + read("gap_frame.cpp")
    )
    s += part("// Conditional enclosures", "// One physical inequality") + part(
        "I reconstruct(", "struct Input"
    )
    return s + read("gap.cpp")


def tiles():
    # Mode 0 tests fixed t, 1 tests fixed c, 2 tests both on each leaf.
    return [(i, j, 2) for j in range(32, 64) for i in (1, 0)] + [
        (i, j, d) for j in range(64, 256) for i in range(3) for d in (0, 1)
    ]


def report(results):
    if len(results) != 1216 or set(results) != set(tiles()):
        raise ValueError("Incomplete cover")
    for lo, hi, mode in [(32, 48, 2), (48, 64, 2), (64, 256, 0), (64, 256, 1)]:
        group = [
            row for (i, j, k), row in results.items() if lo <= j < hi and k == mode
        ]
        total = sum(group, Counter())
        leaves = (total["cells"] + len(group)) // 2
        print(
            f"t in [{lo}/512,{hi}/512]  mode {mode}  {len(group)} tiles  {leaves} leaves  {total['steps']} steps  max depth {max(r['depth'] for r in group)}"
        )
    print(f"PASS  {len(results)} tiles  no unresolved boxes")


def replay(jobs):
    with TemporaryDirectory(prefix="pc3461-gap-") as temp:
        base = Path(temp)
        path, binary = base / "gap.cpp", base / "gap"
        path.write_text(source())
        core.compile_cpp(path, binary)

        def check(tile):
            r = run([binary, *map(str, tile)], text=True, stdout=-1)
            if r.returncode:
                raise RuntimeError(
                    f"Unresolved tile {tile} (exit {r.returncode})\n{r.stdout}"
                )
            return tile, core.read_counts(r.stdout)

        with ThreadPoolExecutor(jobs) as pool:
            report(dict(pool.map(check, tiles())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--source", type=Path, help="write the C++ source for inspection and exit"
    )
    args = parser.parse_args()
    if args.source:
        with args.source.open("x") as out:
            out.write(source())
    else:
        replay(args.jobs)
