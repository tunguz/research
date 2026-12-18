"""Order three, comparison across the second zero. See second43.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile

import first43_reverse
import flux
import lowhigh
import middle
import zerolimit_patch

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")
HERE = Path(__file__).resolve().parent
INTERVAL = ("0", ".00048828125")


def constants():
    assert Q(float(INTERVAL[1])) == Q(1, 2048)
    assert Q(0.0234375) == first43_reverse.H == Q(3, 128)
    m, g, h, x = Q(4, 5), Q(15, 16), Q(3, 128), Q(3, 5)
    assert h / m**3 < 2 * (1 - g)
    assert 12 * g - 4 > 8 - Q(8, 7)
    assert 12 * m - 4 > 8 * m - Q(8, 7)
    assert g - 2 * g * (1 - g) * x > m
    assert x + (3 * m - 1) * x * x > 1
    assert h / Q(7, 10) ** 3 < 2 * (1 - m)
    assert Q("1.77") ** 2 / 4 < 6 * m - 4
    assert Q("2.35") ** 2 < 12 * m - 4
    assert 49 * 2**46 < 2**53


def reverse_source():
    """Keep the series, fixed-Q correction and grid of zerolimit.cpp."""
    s = (HERE / "zerolimit.cpp").read_text()
    s = (
        "// Reverse negative sign through node two. See second43.md.\n"
        + s[s.index("#define PC3461_FACE_SLOPE") :]
    )
    i = s.index("        if (elapsed")
    j = s.index("          if (u.hi()", i)
    s = (
        s[:i]
        + """
        if (elapsed >= .80)
          return OPEN;
        if (v.lo() > 0 || v.hi() < 0) {
          if ((nv % 2 == 0) != (v.lo() > 0)) ++nv;
          if (nv >= 2) return OPEN;
          elapsed = 0;
          if (r.hi() <= -2 || (G.lo() >= .67 && r.hi() <= 0))
            return NODE;
          I S = 2*G*(A+r*U)+G*G*V-A*U;
          if ((G*S+A*H).hi() <= 0 || (G*H).lo() >= .0234375)
            return NODE;
          if (nv == 0 && u.hi() <= 0 && A.hi() < 0 && G.hi() < .8)
            return NODE;
          if (nv == 1) {
"""
        + s[j:]
    )
    for old, new in [
        ("1. / 256;", "1. / 2048;"),
        ("(P - g)).lo() >= 0)", "(P - g)).hi() <= 0 || (g*g*P).lo() >= .0234375)"),
        ("double elapsed = 0;", "double elapsed = 0; int nv=0;"),
        ("if (u.hi() <= 0", "if (u.lo() >= 0"),
        ("return ++gates, HIT;", "return ++gates, HIT;\n           }"),
        ("if (n >= 27)", "if (n >= 34)"),
    ]:
        assert s.count(old) == 1, old
        s = s.replace(old, new)
    return s


def source():
    s = zerolimit_patch.gate(lowhigh.source("strong"))
    gate = (HERE / "zerolimit_gate.hpp").read_text()
    for old, new in [
        (
            "c.hi() < 0 && stage >= 3 && v.lo() > 0",
            "tracked && c.lo() > 0 && flips == 1 && v.hi() < 0",
        ),
        ("u.hi() < 0", "u.lo() > 0"),
        ("r.hi() < -1.9", "r.hi() < -1.9 && (G * H0).hi() < 3./128"),
    ]:
        assert gate.count(old) == 1
        gate = gate.replace(old, new)
    gate = (
        "// Second left node, second reverse node. See second43.md.\n"
        + gate[gate.index("if (tracked") :]
    )
    for old, new in [
        ('#include "zerolimit_gate.hpp"', gate),
        ("n <= 3 ?", "n <= 1 ?"),
        ("double h = 1. / 32768", "double h = 1. / 1048576"),
        (
            "estimate(g + h, q) - estimate(g - h, q)",
            "estimate(g + 2*h, q) - estimate(g, q)",
        ),
        ("if (n >= 55)", "if (n >= 65)"),
    ]:
        assert s.count(old) == 1, old
        s = s.replace(old, new)
    assert "assert(x.r >= 0x1p-45);" in s
    return s


def reverse():
    seen = set()
    rows = []
    for line in (HERE / "second43_reverse.txt").read_text().splitlines():
        tag, *d = line.split()
        assert tag == "PASS"
        (
            i,
            a,
            j,
            b,
            roots,
            splits,
            bound,
            escape,
            node,
            end,
            hit,
            depth,
            states,
            gates,
        ) = map(int, d)
        assert 0 <= i < a <= 120 and 0 <= j < b <= 128
        cells = flux.rectangle(i, a, j, b)
        assert not seen & cells
        seen.update(cells)
        assert roots == 56 * (a - i) * (b - j) and min(map(int, d)) >= 0
        assert roots + splits == bound + escape + node + end + hit
        assert gates == hit and depth <= 34 and 49 * 256 * 2**depth < 2**53
        assert states <= 200 * (roots + 2 * splits)
        rows.append((states, d[:4], [tag, *d]))
    assert seen == flux.rectangle(0, 120, 0, 128)
    print(
        "PASS second zero reverse,",
        len(rows),
        "panels,",
        sum(int(d[-1]) for _, _, d in rows),
        "comparisons,",
        sum(x for x, _, _ in rows),
        "states",
    )
    return rows


def forward():
    rows = []
    strips = {98: [], 99: []}
    for line in (HERE / "second43.txt").read_text().splitlines():
        j, m, n, h, w, q, low, high, *d = line.split()
        j, m, n = map(int, (j, m, n))
        for v in (m, n):
            assert 2 <= v <= 2**16 and v & (v - 1) == 0
        assert Q(1, 2 * m) + Q(1, 2 * n) <= 1
        assert (
            0 < Q(float(h)) <= Q(0.37)
            and 0 < Q(float(w)) <= 4096
            and 0 < Q(float(q)) <= 8
        )
        assert (low, high) == INTERVAL
        a, b, c, e, roots, splits, bound, escape, node, cap, hit, depth, states = map(
            int, d
        )
        assert a == 0 < b <= m and j * n <= c < e <= (j + 1) * n
        assert 56 * b * (e - c) == roots and min(map(int, d)) >= 0
        assert roots + splits == bound + escape + node + cap + hit
        assert depth <= 65 and states <= 200 * (roots + 2 * splits)
        strips[j].append((Q(c, n), Q(e, n), Q(b, 128 * m)))
        rows.append(
            (
                states,
                [*d[:4], low, high, str(128 * m), str(128 * n), h, w, q],
                ["PASS", *d],
            )
        )
    heights = {}
    for j, segments in strips.items():
        edge = Q(j)
        height = Q(1, 128)
        for a, b, v in sorted(segments):
            assert edge == a < b
            edge = b
            height = min(height, v)
        assert edge == j + 1
        heights[j] = height
    print(
        "PASS second zero forward,",
        len(rows),
        "panels,",
        sum(x for x, _, _ in rows),
        "states, g ceilings",
        heights,
    )
    return rows, heights


def replay(code, rows, jobs):
    with tempfile.TemporaryDirectory(prefix="second43-") as tmp:
        exe = Path(tmp) / "check"
        subprocess.run(
            [
                "clang++",
                *middle.FLAGS,
                *flux.FLAGS["edge"],
                "-x",
                "c++",
                "-",
                "-o",
                exe,
            ],
            input=code,
            text=True,
            check=True,
            cwd=HERE,
        )

        def run(row):
            _, args, want = row
            got = subprocess.check_output([exe, "1", *args], text=True)
            assert got.split() == want, (args, got)

        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(run, sorted(rows, reverse=True)))
        print("PASS second zero replay,", len(rows), "panels", flush=True)


def check(jobs=None):
    constants()
    right = reverse()
    left, heights = forward()
    for code, rows in [(reverse_source(), right), (source(), left)]:
        if jobs:
            replay(code, rows, jobs)
    return heights


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument("--jobs", type=int, choices=range(1, 33), metavar="N")
    jobs = p.parse_args().jobs
    first43_reverse.check(bool(jobs))
    flux.constants()
    lowhigh.checks()
    subprocess.run(
        [
            sys.executable,
            "-B",
            "-c",
            "import limit_cone; limit_cone.verify('extended')",
        ],
        cwd=HERE.parent / "positive_orders",
        check=True,
    )
    check(jobs)
