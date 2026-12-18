"""Check the reverse-node cap bound. See neg_low_reverse.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import inf, nextafter
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "positive_orders"))
from verify_one import check_constants

if not __debug__:
    raise RuntimeError("Enable assertions for the reverse-node checks")


def constants():
    check_constants()
    for token in (".54", ".80", "-.16", "-.26", "-1.2", "-.40"):
        assert (
            Q(nextafter(float(token), -inf))
            < Q(token)
            < Q(nextafter(float(token), inf))
        )
    assert Q(34, 64) < Q(".54") < Q(".80") < Q(52, 64)
    assert Q(10, 64) < Q(".16") < Q(48, 64) == Q(3, 4)
    assert Q(-13, 16) - Q(7, 16) < Q("-1.2") < Q("-.40") < Q(-13, 16) + Q(7, 16)
    assert Q(-1, 2) - Q(1, 4) == Q(-3, 4)
    assert Q(-1, 2) + Q(1, 4) > Q("-.26")
    assert (2 + Q("1.2") ** 2 / 4) ** 2 / 8 < Q(3, 4)
    assert Q(0.6875) == Q(11, 16) and Q(0.34) < Q(0.42)
    g, A, r, U, V = sp.symbols("G A r U V")
    field = (
        A,
        r * A / 2 + U,
        6 * g - 2 - r**2 / 2,
        r * U + g * V,
        -3 * r * V / 2 - 10 * U,
    )
    H = g * (2 * g * (1 - g) + r * A + U) - A**2
    ell = 2 * g * (A + r * U) + g**2 * V - A * U
    assert (
        sp.expand(sum(d * sp.diff(H, x) for d, x in zip(field, (g, A, r, U, V))) - ell)
        == 0
    )
    a, z = sp.symbols("a z")
    rhs = r * (a + z) - a**2 + a * z - z**2
    assert sp.expand(4 * rhs - r**2 - 6 * r * a + 3 * a**2 + (2 * z - a - r) ** 2) == 0
    J = rhs - 6 * g + 4 - H / g**2
    energy = (
        H**2 * (4 - 6 * g - a**2 + r * a)
        - ell**2
        + H * ell * (r + a)
        - H * (H / g) ** 2
    )
    assert sp.cancel(H**2 * J.subs(z, ell / H) - energy) == 0
    assert (
        sp.expand(H / g - 2 * g * (1 - g) - U - g * r**2 / 4 + (A - g * r / 2) ** 2 / g)
        == 0
    )
    assert (
        sp.expand(
            2 * g * (1 - g)
            + g * r**2 / 4
            - (2 + r**2 / 4) ** 2 / 8
            + 2 * (g - (2 + r**2 / 4) / 4) ** 2
        )
        == 0
    )
    b = sp.symbols("b")
    assert sp.cancel((2 / b) / (b - 6 / b) - 2 / (b**2 - 6)) == 0
    print("PASS node domain, energy, ratio, pole bound and guard thresholds")


def records():
    panels = {}
    lines = iter((HERE / "neg_low_reverse.txt").read_text().splitlines())
    totals = [0] * 6
    depth = 0
    for i in range(34, 52):
        previous = [0] * 6
        panel = []
        d = 0
        for j in range(10, 48):
            line = next(lines)
            label, *parts = line.split()
            g, a, newdepth, *counts = map(int, parts)
            assert label == "PASS" and (g, a) == (i, j) and len(counts) == 6
            assert d <= newdepth <= 48
            d = newdepth
            delta = [x - y for x, y in zip(counts, previous)]
            assert min(delta) >= 0 and sum(delta[1:5]) == 1 + delta[0]
            assert delta[-1] <= 48 * (1 + 2 * delta[0])
            previous = counts
            panel.append(line)
        totals = [x + y for x, y in zip(totals, previous)]
        depth = max(depth, d)
        panels[i] = panel
    assert next(lines, None) is None
    print(
        f"PASS reverse-node sweep, {18*38} boxes, {18*38+totals[0]} leaves, {totals[4]} endpoint comparisons, {totals[5]} states, depth {depth}"
    )
    return panels


def replay(panels, jobs):
    with tempfile.TemporaryDirectory(prefix="order-two-reverse-") as d:
        exe = Path(d) / "reverse"
        flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
        subprocess.run(
            ["clang++", *flags, str(HERE / "neg_low_reverse.cpp"), "-o", str(exe)],
            check=True,
        )

        def run(i):
            rows = subprocess.check_output(
                [str(exe), str(i), str(i + 1), "10", "48"], text=True
            )
            if rows.splitlines() != panels[i]:
                raise RuntimeError(f"Subdivision differs at panel {i}")
            print(f"PASS replay {i}", flush=True)

        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(run, panels))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--records-only", action="store_true")
    p.add_argument("--jobs", type=int, default=6)
    args = p.parse_args()
    assert 1 <= args.jobs <= 18
    constants()
    panels = records()
    if not args.records_only:
        replay(panels, args.jobs)
