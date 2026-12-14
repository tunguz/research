"""Replay the axis-jet covers in TRIJET.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import floor
import uniform_flow
from middle_flow import compile_cpp
from tube import read


def scalar_source(directory):
    floor.build(directory)
    s = (directory / "floor.cpp").read_text().split("struct Floor {")[0]
    s += read("floor_ext.cpp").split("bool reject")[0]
    if (
        sha256(s.encode()).hexdigest()
        != "bdbb92056f786994111e58975a5f65c303040513b6bdf28d7ee4c9e8cf4a2cef"
    ):
        raise RuntimeError("The scalar flow in FLOOR.md has changed")
    # Use (P,D,g) directly. No inversion of the angular constant in the series.
    return s.replace(
        "K=8*m*m*m*(1-m)*(1-m)*(1-2*m), P=X, D0=T0, g0=K/(2*P*D0);", "P=X, D0=T0, g0=m;"
    ) + read("trijet.cpp")


def flow_source():
    s = uniform_flow.source()
    if (
        sha256(s.encode()).hexdigest()
        != "f28d35374f773def81648c2067bca37e1d166daa3b16928d2b3c7b155ea8d9e1"
    ):
        raise RuntimeError("The physical flow in UNIFORM_FLOW.md has changed")

    def replace(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise RuntimeError(old)
        s = s.replace(old, new)

    # Generalize the direction (slope,1,0) to the three jet components.
    replace("X, the tilted volume, and m.", "the sheared g, L and J.")
    replace("I slope;", "std::array<I,3> slope;")
    replace(
        "slope * a[0][i] + a[1][i]",
        "slope[0] * a[0][i] + slope[1] * a[1][i] + slope[2] * a[2][i]",
    )
    replace(
        "abs(a[0]) * u.w[0] + abs(a[1])",
        "abs(a[0]) * u.w[0] + abs(a[1])*u.w[1] + abs(a[2])*u.w[2]",
    )
    s = (
        s[: s.index("struct Input {")]
        + read("trijet_axis.cpp")
        + s[s.index("  JT y[32]") :]
    )
    # Always reconstruct the volume from G and L. J may meet zero.
    replace("I centered(const Box&,const Pars&,int);", "")
    replace(
        "The constraint gives two independent enclosures of u.",
        "Use the constraint without dividing by J.",
    )
    replace(
        "I U = c.m.hi()>.47 ? 3*logRatio(G/c.m)+logRatio(l/c.L0) : -centered(u,c,2)-centered(u,c,4);",
        "I U = 3*logRatio(G/c.m)+logRatio(l/c.L0);",
    )
    replace("I W = centered(u,c,2);", "I W = logRatio(l/c.L0);")
    s = (
        s[: s.index("I dU = c.m.hi()")]
        + "I dU = 3*Gt/G+dl/l;\n"
        + s[s.index("    I de = -(dl / l") :]
    )
    return s[: s.index("// The initial angular parameter")] + read("trijet_flow.cpp")


def tiles():
    bounds = [(i, n) for i in (0, 1, 2) for n in range(16)]
    physical = [
        (n, i, j)
        for i in range(-9, -4)
        for n in reversed(range(10, 16))
        for j in range(6)
    ]
    return bounds + physical


def audit(lines, jobs):
    rows = {}
    for line in lines:
        tag, *numbers = line.split()
        fields = tuple(map(int, numbers))
        key = fields[:-7]
        if tag != "PASS" or key in rows or len(key) not in (2, 3):
            raise ValueError(line)
        cells, germs, steps, good, drops, cuts, depth = fields[-7:]
        if (
            min(fields[-7:]) < 0
            or cells != 2 * (good + drops + cuts) - 1
            or germs > cells
            or (len(key) == 3 and germs + cuts != cells)
            or (len(key) == 2 and key[0] != 1 and good)
        ):
            raise ValueError(line)
        rows[key] = fields[-7:]
    if set(rows) != set(jobs):
        raise ValueError("Incomplete cover")
    for i, tag in enumerate(
        ["P upper bound", "scalar cut", "small P", "physical flow"]
    ):
        pieces = [
            row for key, row in rows.items() if (key[0] if len(key) == 2 else 3) == i
        ]
        if not pieces:
            continue
        totals = [sum(col) for col in list(zip(*pieces))[:-1]]
        print(
            "PASS",
            tag,
            len(pieces),
            "tiles",
            *totals,
            "max depth",
            max(p[-1] for p in pieces),
        )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--scalar-only", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--source", type=Path, help="fresh directory for the generated C++ files"
    )
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    args = parser.parse_args()
    jobs = [j for j in tiles() if not args.scalar_only or len(j) == 2]
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), jobs)
        return
    with TemporaryDirectory(prefix="pc3461-trijet-") as temp:
        folder = Path(temp)
        sources = {2: scalar_source(folder)}
        if not args.scalar_only:
            sources[3] = flow_source()
        if args.source:
            args.source.mkdir()
            for i, s in sources.items():
                (args.source / f"jets{i}.cpp").write_text(s)
            return
        binaries = {}
        for i, s in sources.items():
            path = folder / f"jets{i}.cpp"
            path.write_text(s)
            binaries[i] = path.with_suffix("")
            compile_cpp(path, binaries[i])

        def verify(key):
            answer = run([binaries[len(key)], *map(str, key)], text=True, stdout=-1)
            if answer.returncode or answer.stdout.split()[: 1 + len(key)] != [
                "PASS",
                *map(str, key),
            ]:
                raise RuntimeError(
                    f"Failed cover {key} with exit {answer.returncode}\n{answer.stdout}"
                )
            return answer.stdout.strip()

        # Start the most expensive tiles early and keep a fixed log order.
        def priority(key):
            return len(key) == 2 or key[-1] != 2

        order = sorted(jobs, key=priority)
        with ThreadPoolExecutor(args.jobs) as pool:
            completed = dict(zip(order, pool.map(verify, order)))
        lines = [completed[key] for key in jobs]
        audit(lines, jobs)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
