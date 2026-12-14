"""Physical-coordinate part of the 5z cover in COMPACT_FLOW.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import trijet
from middle_flow import compile_cpp


def source():
    s = trijet.flow_source()
    if (
        sha256(s.encode()).hexdigest()
        != "c15261a95697fbd08470d9c6f267e31618fe296d4888bcabd1ced3bf4f81d19a"
    ):
        raise RuntimeError("The calculation in TRIJET.md has changed")

    def sub(a, b):
        nonlocal s
        if s.count(a) != 1:
            raise ValueError(a)
        s = s.replace(a, b)

    # Retain the angular inversion on [15/32,1/2].
    sub("G.hi() < .625", "G.hi() < .25")
    sub("K.lo() > .01 || P.lo() > .0390625", "K.lo() > .015625 || P.lo() > .125")
    sub("P.hi() < .001953125", "P.hi() < .0078125")
    s = (
        s[: s.index("    if (t.lo() > .25")]
        + """    if (t.lo()>.21 || t.hi()<.08 || (4*P-2*m*(1-m)).lo()>0) {
          ++cut;
          return true;
        }
        if(t.lo()>.04) {
          I alpha = root(t);
          bool outside=(2*(1-G*alpha)*(P-G*t*alpha)-J*P*.5*t*alpha).hi()<0;
          I z=3*m-1;
          try {
            I V=-logarithm(t);
            outside=outside || (V-4*z).hi()<0 || (V-5*z).lo()>0;
          } catch(Bad&) {}
          if(outside){ ++cut;return true;}
    """
        + s[s.index("      if (test(a, Pars(m, t), t))") :]
    )
    sub(
        "n < 10 || n > 15 || i < -9 || i > -5 || j < 0 || j >= 6",
        "n < 4 || n > 15 || i < -7 || i > -2 || j < 0 || j >= 17",
    )
    return s


def tiles():
    return [(n, i, j) for n in range(4, 16) for i in range(-7, -1) for j in range(17)]


def audit(lines):
    results = {}
    for line in lines:
        tag, *fields = line.split()
        values = list(map(int, fields))
        key = tuple(values[:3])
        if tag != "PASS" or key in results or len(values) != 10:
            raise ValueError(line)
        cells, germs, steps, good, drops, cuts, depth = values[3:]
        # A parent with t not separated from zero can subdivide
        # before attempting its axis series.
        if (
            min(values[3:]) < 0
            or cells != 2 * (good + drops + cuts) - 1
            or not good + drops <= germs <= cells - cuts
        ):
            raise ValueError(line)
        results[key] = values[3:]
    if set(results) != set(tiles()):
        raise ValueError("Incomplete physical cover")
    cells, _, steps, good, drops, cuts = [
        sum(col) for col in list(zip(*results.values()))[:-1]
    ]
    print(
        "PASS physical",
        len(results),
        "tiles",
        cells,
        "nodes",
        good + drops + cuts,
        "leaves",
        steps,
        "steps",
        max(r[-1] for r in results.values()),
        "max depth",
    )
    print("Decisions", good, "transverse", drops, "flow exclusions", cuts, "input cuts")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--record", type=Path)
    mode.add_argument("--source", type=Path)
    mode.add_argument("--audit", type=Path)
    args = parser.parse_args()
    jobs = tiles()
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines())
        return
    if args.source:
        with args.source.open("x") as f:
            f.write(source())
        return
    with TemporaryDirectory(prefix="pc3461-jets-") as tmp:
        path = Path(tmp) / "jets.cpp"
        binary = path.with_suffix("")
        path.write_text(source())
        compile_cpp(path, binary)

        def check(tile):
            r = run([binary, *map(str, tile)], text=True, stdout=-1)
            if r.returncode or r.stdout.split()[:4] != ["PASS", *map(str, tile)]:
                raise RuntimeError(
                    f"Unresolved tile {tile} (exit {r.returncode})\n{r.stdout}"
                )
            return r.stdout.strip()

        order = sorted(
            jobs, key=lambda a: (abs(a[2] - 2), abs(a[0] - 10), abs(a[1] + 4))
        )
        with ThreadPoolExecutor(args.jobs) as pool:
            results = dict(zip(order, pool.map(check, order)))
        lines = [results[k] for k in jobs]
        audit(lines)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
