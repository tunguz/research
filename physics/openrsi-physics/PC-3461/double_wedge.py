"""Replay the two double-end grids in DOUBLE_WEDGE.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import ratio_flow

LABELS = ("core", "flank")


def tiles():
    for n, j in product(range(500, 512), range(108, 116)):
        yield (0, 1, j, n)
        yield (1, 1, j, n, 0)


def source(i):
    s = ratio_flow.source(10)
    if (
        sha256(s.encode()).hexdigest()
        != "608a18e87909799beb4d566dd2361e412e2c34badb51e0a15722834749112cc7"
    ):
        raise ValueError("Changed bottom solver")
    adj = Path(__file__).with_name("adjoint_start.cpp").read_text()
    if (
        sha256(adj.encode()).hexdigest()
        != "2eb1d3d58fe693d1b65143a8f15f1e798fa73e6a0cc42074bcad9d9ca66aa247"
    ):
        raise ValueError("Changed adjoint lift")

    def sub(x, y):
        nonlocal s
        if s.count(x) != 1:
            raise ValueError(x)
        s = s.replace(x, y)

    # The same source was used to explore more distant bins. Only the
    # first group (k=0) of the second solver is part of this proof.
    sub("x0.lo()>10.0625", "x0.lo()>12.25 || (768*t).lo()>1")
    a = s.index("  auto mul =", s.index("  R.grow(W, wtW);"))
    b = s.index("  for (int i = 0; i < 5; i++) {", a)
    s = s[:a] + adj + s[b:]
    if i == 0:
        sub("i = 4; i < 161;", "i = 4; i < 23;")
        sub(
            "24, j.X.lo()<.55 ? .25 : .375",
            "30, j.X.lo()<.43 ? .25 : j.X.lo()<.68 ? .375 : j.X.lo()<.83 ? .5 : j.X.lo()<1.09 ? .5625 : .625",
        )
    else:
        sub("if (argc != 4)", "if (argc != 5)")
        sub("i = 4; i < 161;", "i = edge[k]; i < edge[k+1];")
        sub(
            "Test sol;",
            "int k=std::atoi(argv[4]); if(k<0||k>=6)return 2; int edge[]={23,27,31,35,41,53,196}; Test sol;",
        )
        sub("24, j.X.lo()<.55 ? .25 : .375", "30, .59375")
    return s


record = ratio_flow.record


def audit(lines, parts=range(len(LABELS))):
    expected = {k for k in tiles() if k[0] in parts}
    total = {i: Counter() for i in parts}
    depths = {i: 0 for i in parts}
    for row in lines:
        data = tuple(map(int, row.split()))
        key = data[:-7]
        if key not in expected or min(data[-7:]) < 0:
            raise ValueError(row)
        expected.remove(key)
        i = key[0]
        cells, germs, steps, good, drops, cuts, depth = data[-7:]
        roots = (19, 4)[i]
        if (
            cells < roots
            or cells != 2 * (good + drops + cuts) - roots
            or cells != germs + cuts
            or depth > 61
        ):
            raise ValueError(row)
        depths[i] = max(depths[i], depth)
        total[i].update(
            tiles=1,
            cells=cells,
            attempts=germs,
            steps=steps,
            transverse=good,
            excluded=drops,
            cuts=cuts,
        )
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    for i, counts in total.items():
        print("PASS", LABELS[i], dict(counts), "depth", depths[i])
    print("Total", dict(sum(total.values(), Counter())))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--part", choices=LABELS)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    mode.add_argument(
        "--sample",
        type=Path,
        help="Audit a full record and reintegrate one tile per selected solver",
    )
    args = p.parse_args()
    parts = [LABELS.index(args.part)] if args.part else range(len(LABELS))
    if args.audit:
        print("Tile counts only, no integrations")
        audit(args.audit.read_text().splitlines(), parts)
        return
    if args.sample:
        rows = args.sample.read_text().splitlines()
        audit(rows)
        saved = {tuple(map(int, row.split()[:-7])): row for row in rows}
    with TemporaryDirectory(prefix="pc3461-wedge-") as d:
        root = Path(d)
        if args.source:
            args.source.mkdir()
        for i in parts:
            src = (args.source or root) / (LABELS[i] + ".cpp")
            src.write_text(source(i))
            if not args.source:
                compile_cpp(src, root / LABELS[i])
        if args.source:
            return

        def check(key):
            binary = root / LABELS[key[0]]
            proc = run([binary, *map(str, key[1:])], text=True, stdout=-1)
            if proc.returncode:
                raise RuntimeError(f"Failed {key}\n{proc.stdout}")
            return record(key, proc.stdout)

        keys = [key for key in tiles() if key[0] in parts]
        if args.sample:
            # Avoid empty tiles and keep this quick check much cheaper than a full run.
            keys = [
                min(
                    (k for k in keys if k[0] == i),
                    key=lambda k: abs(int(saved[k].split()[-5]) - 510000),
                )
                for i in parts
            ]

        order = sorted(keys, key=lambda key: key[2])
        with ThreadPoolExecutor(args.jobs) as pool:
            outputs = dict(zip(order, pool.map(check, order)))
        if args.sample:
            for key in keys:
                if outputs[key] != saved[key]:
                    raise ValueError(f"Changed counts on {key}")
                print("PASS sample", LABELS[key[0]], outputs[key])
            return
        lines = [outputs[k] for k in keys]
        audit(lines, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
