"""Sheared interval bounds below g=3/4. See contact_interval.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run

import contact_interval as base
from halfline_vertex import compile_cpp, sub


def source():
    s = base.source() + "\n"
    if (
        sha256(s.encode()).hexdigest()
        != "38c9a7ad98787f7e5d865b65c743b514b73226654b6f7d41039ccb4be094dbe1"
    ):
        raise RuntimeError("Review the changed vertex solver")
    return s


def small_sum():
    s = source()
    s = sub(s, "g.lo() > 1)", "g.lo() > .5)")
    s = sub(s, "lo = 1 - 2 * s;", "lo = 0.; s=.25;")
    s = sub(s, "I g(1 - s + .5 * t,", "I g(.5 - s + .5 * t,")
    s = sub(s, "min(2 * r, .0625)", "2 * r")
    s = sub(s, "cells > 400000", "cells > 50000")
    s = sub(s, "!ver && P.lo() >= 1 / (16 * lo * lo)", "!ver && (g*g*P).hi() < 1./8192")
    return sub(s, "n < 6 ? 0 :", "n < 8 ? 0 :")


def middle():
    s = source()
    # For power 2 take g in [1/2, 3/4] and P up to 1/4.
    s = sub(s, "g.lo() > 1)", "g.lo() > .75)")
    s = sub(s, "lo = 1 - 2 * s;", "lo = (power-2)/16.+.5; s=(.75-lo)/2;")
    s = sub(s, "I g(1 - s + .5 * t,", "I g(.75 - s + .5 * t,")
    s = sub(s, "min(2 * r, .0625)", "min(2 * r, .125)")
    s = sub(s, "cells > 400000", "cells > 600000")
    s = sub(s, "n < 6 ? 0 :", "n < 6 ? 1 :")
    # Preserve the exact translation unit, including its progress diagnostics.
    return sub(
        s,
        "++cells;",
        r"""++cells;
  if (cells%50000==0) {printf("log %ld %.3g %.3g %.3g %ld\n",cells,s.x,P.x,H.x,steps); fflush(stdout);}""",
    )


def parse(stdout, key):
    lines = stdout.strip().splitlines()
    if not lines or not all(line.startswith("log ") for line in lines[:-1]):
        raise ValueError(stdout)
    data = lines[-1].split()
    if (
        data[::2] != "power exponent cells good excluded steps depth".split()
        or len(data) != 14
    ):
        raise ValueError(stdout)
    p, n, c, u, v, k, d = map(int, data[1::2])
    if (n, p) != key or c != 2 * (u + v) - 1 or min(c, k) <= 0 or min(d, u, v) < 0:
        raise ValueError(stdout)
    return Counter(cells=c, good=u, excluded=v, steps=k), d


def check(exe, key):
    res = run([exe, *map(str, key)], capture_output=True, text=True)
    if res.returncode:
        raise RuntimeError((key, res.stdout, res.stderr))
    return parse(res.stdout, key)


def small_sum_margins():
    m = Q(12, 25)
    # Here sqrt(P) <= 1/2 and D <= 1/4.
    assert 1 / Q(8192) / 16 < (8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)) ** 2
    assert 768 / Q(8192) < 2 * m**3 * (1 - m)
    # P D^2 <= 4 (P + D)^3 / 27.
    assert 8 * Q(4, 27) * Q(1, 4) ** 3 < 16 * m**6 * (1 - m) ** 2


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--source", choices=("middle", "sum"))
    parser.add_argument("--part", choices=("middle", "sum", "both"), default="both")
    opts = parser.parse_args()
    if not __debug__ or opts.jobs < 1:
        parser.error("Enable assertions and use a positive number of jobs")
    codes = {"sum": small_sum(), "middle": middle()}
    if opts.source:
        print(codes[opts.source], end="")
        return
    small_sum_margins()
    groups = {
        "sum": [(n, 2) for n in range(3, 8)],
        "middle": [(n, 2) for n in (2, 3, 4, 1, 0, 5, 6, 7, -1, -2)],
    }
    assert sorted(n for n, _ in groups["middle"]) == list(range(-2, 8))
    with TemporaryDirectory() as td, ThreadPoolExecutor(opts.jobs) as pool:
        for name, tasks in groups.items():
            if opts.part not in ("both", name):
                continue
            total = Counter()
            cpp = Path(td) / (name + ".cpp")
            cpp.write_text(codes[name])
            exe = cpp.with_suffix("")
            compile_cpp(cpp, exe)
            for key, (counts, depth) in zip(
                tasks, pool.map(lambda key: check(exe, key), tasks)
            ):
                total.update(counts)
                print("PASS", name, key, dict(counts), "depth", depth, flush=True)
            print("PASS", name, len(tasks), "tiles", dict(total), flush=True)


if __name__ == "__main__":
    main()
