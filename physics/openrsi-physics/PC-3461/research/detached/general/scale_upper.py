"""Continuous four-direction check for the last two warp tiles and full-band replay."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import finite_angle
import scale_angle
import scale_reduce
from halfline_vertex import compile_cpp, sub


def source():
    s = scale_angle.source("X")
    # All incoming cones allow negative R on a stable trajectory.
    assert s.count("c.d.lo()<=.30") == 2
    s = s.replace("c.d.lo()<=.30", "c.d.lo()<=0.")
    s = sub(s, "if ((U/c.z).lo() < -2.0) return false;", "")
    s = sub(
        s,
        "  if (R.lo() < -1.1",
        """  if ((R*(1-2*U/(15*c.z))).hi()<-1) throw Drop{};
  if ((U/c.z).lo() < -4.25) return false;
  if (R.lo() < -1.1""",
    )
    # Varying widths from TAPERED_STRIP, extended to increasing K.
    s = sub(s, "R.hi()<1.20 && E.mag()<1.5", "R.hi()<1.20 && E.mag()<2.5")
    s = sub(
        s,
        "      {0,.25,2,2",
        """      {0,.15,4.25,5.5,2.5,1.20,2.6,2.6,2.90,6.25,9.90,4.30,0},
      {0,.25,2,2""",
    )
    s = sub(
        s,
        "      double v=D.lo();",
        """      double KW=K-(Mx==4.25?.35*cap:0.),CW=C-(Mx==4.25?.45*cap:0.);
      double v=D.lo();""",
    )
    s = sub(s, "(K-1.e-8)", "(KW-1.e-8)")
    s = sub(s, "(C*C-1.e-8)", "(CW*CW-1.e-8)")
    # Frame choice is heuristic. Its inverse and transport against the
    # original columns are still enclosed at each step.
    s = sub(
        s,
        "  chooseFrame(q);",
        """  if(u.t==0)q={prop[3],prop[0],prop[2],prop[5],prop[1],prop[4]};
  chooseFrame(q);""",
    )
    s = sub(s, "l < .8)", "l < .16)")
    s = sub(s, "cells>85000", "cells>240000")
    s = sub(s, ".06*h,.12*abs(s.x)", ".03*h,.055*abs(s.x)")
    s = sub(s, "assert(mode>=0 && mode<=16);", "assert(mode>=1 && mode<=128);")
    s = sub(
        s,
        "if(mode)g=I((i+(mode-.5)/16)/32.,1./1024);",
        """g=I((i+((mode-1)%16+.5)/16)/32.,1./1024);
 P=I((j+((mode-1)/16+.5)/8)/16.,1./256);""",
    )
    assert (
        sha256(s.encode()).hexdigest()
        == "14289c89a52272fbcca59017ed0ca85386a4836c12ad4a39ba9bb7490c0cd69b"
    )
    return s


def keys(full=False):
    if full:
        for i, j, m in finite_angle.keys():
            if i < 2:
                yield "L", i, j, m
        yield from scale_angle.keys()
    for i in (9, 10):
        for j in range(3, 8):
            for mode in range(1, 129):
                yield "U", i, j, mode


def check_coverage(work, full):
    # Each coordinate cell labels 1/16 of a warp tile and 1/8 of a pressure
    # tile. Count exactly once, with shared boundaries included on both sides.
    covered = Counter()
    for case, i, j, mode in work:
        if case == "U":
            covered[i, j, (mode - 1) % 16, (mode - 1) // 16] += 1
        else:
            for x in range(16) if mode == 0 else [mode - 1]:
                for y in range(8):
                    covered[i, j, x, y] += 1
    expected = {
        (i, j, x, y)
        for i in range(0 if full else 9, 11)
        for j in range(3, 8)
        for x in range(16)
        for y in range(8)
    }
    assert set(covered) == expected and set(covered.values()) == {1}


def records():
    header, *rows = Path(__file__).with_suffix(".tsv").read_text().splitlines()
    assert header.split() == "i j mode nodes positive excluded steps depth".split()
    assert len(rows) == 1280
    for row, key in zip(rows, keys()):
        i, j, m, n, p, e, s, d = map(int, row.split())
        assert ("U", i, j, m) == key and min(p, e, s, d) >= 0 and n == 2 * (p + e) - 1


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument(
        "--all", action="store_true", help="Include the low and middle warp ranges"
    )
    parser.add_argument(
        "--algebra",
        action="store_true",
        help="Only check the partitions, logs, hashes and rational margins",
    )
    parser.add_argument("--source", action="store_true")
    opts = parser.parse_args()
    if not __debug__ or opts.jobs < 1:
        parser.error("Use assertions and a positive job count")
    if opts.source:
        print(source(), end="")
        return
    work = list(keys(opts.all))
    check_coverage(work, opts.all)
    finite_angle.algebra()
    scale_reduce.margins()
    records()
    code = {"U": source()}
    if opts.all:
        scale_angle.check_records()
        code["L"] = finite_angle.source()
        code.update({case: scale_angle.source(case) for case in scale_angle.HASH})
    print("PASS partition, hashes and algebra for", len(work), "roots", flush=True)
    if opts.algebra:
        return
    with TemporaryDirectory() as folder:
        exes = {}
        for case, s in code.items():
            path = Path(folder) / f"{case}.cpp"
            path.write_text(s)
            exes[case] = path.with_suffix("")
            compile_cpp(path, exes[case])

        def one(key):
            case, i, j, m = key
            counts, d = finite_angle.check(exes[case], (i, j, m))
            print(case, i, j, m, *counts.values(), d, flush=True)
            return counts, d

        # Interleave tile indices so the longest roots start early.
        work.sort(key=lambda k: (k[3], -k[1], k[2]))
        with ThreadPoolExecutor(opts.jobs) as pool:
            rows = list(pool.map(one, work))
    for i in sorted({k[1] for k in work}):
        part = [v for k, v in zip(work, rows) if k[1] == i]
        print(
            "PASS",
            i,
            len(part),
            sum((n for n, _ in part), Counter()),
            max(d for _, d in part),
        )
    print(
        "PASS total",
        len(work),
        sum((n for n, _ in rows), Counter()),
        max(d for _, d in rows),
    )


if __name__ == "__main__":
    main()
