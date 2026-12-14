"""Replay the tilted band in TILTED_STRIP.md with Clang C++20."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import volume_cut
from middle_flow import compile_cpp


def source():
    s = volume_cut.source(0, None)
    digest = "9457b88cd9bd8aa28906f11c8acc5a343e48b370a5c96343960d57199ac78314"
    if sha256(s.encode()).hexdigest() != digest:
        raise ValueError("Review the upstream volume solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    sub("(V-6*z).hi()<0 || (V-7*z).lo()>0", "(V-7*z).hi()<0 || (V-12*z).lo()>0")
    sub("I r4=root(rt),r=r4*root(root(r4))*root(root(root(r4)));", "I r=root(rt);")
    sub("I b=r*root(root(root(root(r4))));", "I b=r;")
    sub("tilt = 0.;", "tilt = -16.;")
    sub("a.m - 7. / 16", "a.m - 11. / 32")
    sub("t = a.t, m = a.m", "t = actual(a), m = a.m")
    sub("i = 6; i < (n<112?32:24)", "i = 11; i < 22")
    sub("sol.last = n >= 117;", "sol.last = false;")
    s = (
        s[:s.index("  if (n < 85")]
        + """
  if(side!=1 || j<20 || j>=26 || n<350 || n>=363) return 2;
  I m((n+.5)/1024,1./2048);
  I v((j+.5)/32,1./64);
"""
        + s[s.index("  Test sol;"):]
    )
    return s


def bounds():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    z0, z1 = Q(52, 128) ** 4, Q(1, 16)
    m0, m1 = (1 + z0) / 3, (1 + z1) / 3
    assert Q(350, 1024) <= m0 < m1 <= Q(363, 1024)
    assert m1 == Q(17, 48)

    def angular(m):
        return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)

    top = Q(32, 729)
    assert angular(m1) == Q(33049751, 764411904)
    fraction = 100 * (top - angular(m1)) / top
    assert Q("1.5040665") < fraction < Q("1.5040666")
    ratio = (top - angular(m1)) / (top - angular(m0))
    assert Q("5.34067") < ratio < Q("5.34068")

    def exp(x):
        assert 0 <= x <= 1
        low = sum(x**i / factorial(i) for i in range(12))
        return low, low + 2 * x**12 / factorial(12)

    vmax = 12 * z1
    assert 1 / exp(vmax)[1] > Q(4, 9) > Q(1, 16)
    # X is between exp(-5/16) and exp(5/16).
    assert (Q(1, 6) + Q(1, 4)) * vmax == Q(5, 16)
    r = exp(Q(5, 16))[1]
    assert Q(11, 16) < 1 / r and r < Q(22, 16)

    def shift(z):
        return Q(16, 3) * (z - Q(1, 32))

    assert 1 / exp(vmax)[1] + shift(z1) > Q(20, 32)
    for z in (z0, z1):
        assert 1 / exp(7 * z)[0] + shift(z) < Q(26, 32)
    # The rectangular cover itself has positive t bounded away from one.
    assert Q(20, 32) - 16 * (Q(363, 1024) - Q(11, 32)) == Q(29, 64)
    assert Q(26, 32) - 16 * (Q(350, 1024) - Q(11, 32)) == Q(27, 32)
    print("PASS exact angular and grid bounds", flush=True)


def tiles():
    return [(j, n) for j in reversed(range(20, 26)) for n in range(350, 363)]


def audit(lines):
    pending = set(tiles())
    totals = [0] * 6
    largest = 0
    for row in lines:
        j, n, cells, germs, steps, good, drops, cut, depth = map(int, row.split())
        if (j, n) not in pending:
            raise ValueError(row)
        pending.remove((j, n))
        counts = [cells, germs, steps, good, drops, cut]
        if (
            min(counts) < 0
            or cells < 11
            or cells != 2 * (good + drops + cut) - 11
            or cells != germs + cut
            or not 0 <= depth <= 61
        ):
            raise ValueError(row)
        totals = [a + b for a, b in zip(totals, counts)]
        largest = max(largest, depth)
    if pending:
        raise ValueError(f"Missing {len(pending)} tiles")
    print("PASS", len(tiles()), "tiles, cells germs steps good drops cuts depth")
    print(*totals, largest)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--source", type=Path)
    args = parser.parse_args()
    bounds()
    if args.audit:
        print("Tile counts only, no integrations")
        audit(args.audit.read_text().splitlines())
        return
    if args.source:
        with args.source.open("x") as f:
            f.write(source())
        return
    with TemporaryDirectory(prefix="pc3461-tilted-") as folder:
        exe = Path(folder) / "tilted"
        cpp = exe.with_suffix(".cpp")
        cpp.write_text(source())
        compile_cpp(cpp, exe)

        def attempt(key):
            r = run([exe, "1", *map(str, key)], text=True, stdout=-1)
            if r.returncode:
                raise RuntimeError(f"Unresolved tile {key}\n{r.stdout}")
            return volume_cut.record((0, 1, *key), r.stdout).split(maxsplit=2)[2]

        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(attempt, tiles()))
        audit(lines)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
