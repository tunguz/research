"""Right-to-left node comparisons for order three. See right43.md."""

from pathlib import Path
import subprocess
import tempfile

import flux
import lowhigh
import middle
import zerolimit_patch

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

HERE = Path(__file__).resolve().parent


def source(sharp=False, cone=False):
    """Use the opposite-end criterion in the forward high-q solver."""
    src = zerolimit_patch.gate(lowhigh.source("strong"))
    pairs = (
        ("struct Middle : Test {", "struct Middle : Test {\n  long paired = 0;"),
        ('#include "zerolimit_gate.hpp"', ""),
        ('#include "../order_two/axis_quad.hpp"', '#include "right43_node.hpp"'),
        ('#include "../positive_orders/limit_extended.hpp"', ""),
        ("      assert(high <= 1. / 256);", "      assert(high <= 1. / 1024);"),
        (
            "// Return inequalities with b-dependent weights on the last quadrant.",
            '#include "right43_gate.hpp"',
        ),
        (
            "elapsed = (I(elapsed) + h).hi();",
            """if (stage == 5 && (u*10 + v).hi() < 0)
          h = min(h, .0625);
        elapsed = (I(elapsed) + h).hi();""",
        ),
    )
    for before, after in pairs:
        assert src.count(before) == 1, before
        src = src.replace(before, after)
    if sharp:
        assert src.count("if (n >= 55)") == 1
        src = src.replace("if (n >= 55)", "if (n >= 65)")
        src = src.replace(
            '#include "right43_gate.hpp"',
            '#include "right43_sharp.hpp"\n#include "right43_gate.hpp"',
        )
    if cone:
        assert sharp
        src = src.replace(
            '#include "right43_sharp.hpp"',
            '#include "right43_cone.hpp"\n#include "right43_sharp.hpp"',
        )
    return src


def build(src, exe):
    subprocess.run(
        ["clang++", *middle.FLAGS, *flux.FLAGS["edge"], "-x", "c++", "-", "-o", exe],
        input=src,
        text=True,
        cwd=HERE,
        check=True,
    )


def matrix_check(flip=False):
    """Check the cap comparison on five t panels, t = 1 / b."""
    from fractions import Fraction as F
    from itertools import product
    import sys

    sys.path.insert(0, str(HERE.parent / "positive_orders"))
    from limit_cone import (
        bernstein,
        check_interpolation,
        combination,
        gap,
        positive,
        read_header,
    )

    check_interpolation()
    name = "right43_flip.hpp" if flip else "right43_cone.hpp"
    c0, c1 = read_header(HERE / name)
    # Express C0+(5t-1)C1 in the evaluator's basis (1,z,10t-19/5).
    forms = tuple(
        combination(w, (c0, c1))
        for w in (
            (1, F(9, 10)),
            (0, 0),
            (0, F(1, 2)),
        )
    )
    edges = tuple(map(F, ("0", "1/5", "3/10", "7/20", "3/8", "1/2" if flip else "4/9")))
    count = 0
    for lo, hi in zip(edges, edges[1:]):
        top = min(F(1), (4 + lo**-2) / 12) if lo else F(1)
        corners = (
            product(
                (F(0), F(".41")),
                (F("-.82"), F(0)),
                (F("-.82"), F(0)),
                (F("-2.132"), F(0)),
            )
            if flip
            else product(
                (F(".6"), top), (F(0), F(".21")), (F(0), F(".2")), (F(0), F(".6"))
            )
        )
        for g, a, u, v in corners:
            vals = [
                gap(lo + (hi - lo) * i / 3, g, a, u, v, False, forms, F(2, 5))
                for i in range(4)
            ]
            for matrix in bernstein(vals):
                positive([list(row) for row in matrix])
                count += 1
    assert count == 320
    if flip:
        j = F(13, 5)
        assert -10 + 5 * j - F(".41") * j**2 > 0
        assert F(".41") * j < 2 and F(".82") * j == F("2.132")
    print(f"PASS 320 exact matrix inequalities for {name}")


def reverse():
    """Check the record of the first node from the right."""
    out = []
    for i, line in enumerate((HERE / "right43.txt").read_text().splitlines(), 69):
        label, *s = line.split()
        assert label == "PASS"
        a, b, l, h, roots, split, bound, escape, off, end, hit, depth, work, signs = (
            map(int, s)
        )
        assert (a, b, l, h) == (i, i + 1, 0, 128)
        assert roots == 56 * 128 and min(map(int, s)) >= 0
        assert roots + split == bound + escape + off + end + hit
        assert end == 0 and hit == signs and work <= 200 * (roots + 2 * split)
        assert depth <= 41 and 49 * 64 * 2**depth < 2**53
        out.append(("reverse", s[:4], s))
    assert len(out) == 104 - 69
    report("right", out)
    return out


def report(name, rows):
    leaves = sum(int(s[4]) + int(s[5]) for _, _, s in rows)
    hits = sum(int(s[10]) for _, _, s in rows)
    depth = max(int(s[11]) for _, _, s in rows)
    states = sum(int(s[12]) for _, _, s in rows)
    print(
        f"PASS {name}, {len(rows)} panels, {leaves} leaves, {hits} strict tests, "
        f"{states} states, depth {depth}",
        flush=True,
    )


def forward():
    """Check coverage in (128g,128q) for each column of the left record."""
    from fractions import Fraction as F

    out = []
    areas = {}
    name, band = "right43_forward.txt", (0, F(1, 2048))
    for line in (HERE / name).read_text().splitlines():
        mode, j, m, n, h, w, q, low, high, *s = line.split()
        assert mode in ("paired", "sharp", "cone")
        assert (F(float(low)), F(float(high))) == band
        assert 0 < float(h) <= 0.37 and 0 < float(w) <= 4096 and 0 < float(q) <= 8
        j, m, n = map(int, (j, m, n))
        assert m == n == 32
        assert F(1, 2 * m) + F(1, 2 * n) <= 1
        a, b, l, r, roots, split, bound, escape, off, end, hit, depth, work = map(
            int, s
        )
        assert min(map(int, s)) >= 0
        assert 0 <= a < b <= m and j * n <= l < r <= (j + 1) * n
        assert roots == 56 * (b - a) * (r - l)
        assert bound + escape + off + end + hit == roots + split and work <= 200 * (
            roots + 2 * split
        )
        assert depth <= (55 if mode == "paired" else 65)
        # The C++ bisection also checks radius >= 2^-45 before every split.
        # That lower bound applies even beyond the naive depth-only estimate.
        cells = {(x, y) for x in range(a, b) for y in range(l, r)}
        used = areas.setdefault(j, set())
        assert not used & cells
        used.update(cells)
        args = [*s[:4], low, high, str(128 * m), str(128 * n), h, w, q]
        out.append((mode, args, s))
    assert all(len(cells) == 32**2 for cells in areas.values())
    report(name, out)
    return out, {(0, j) for j in areas}


def replay(rows, jobs):
    from concurrent.futures import ThreadPoolExecutor

    assert 1 <= jobs <= 32
    with tempfile.TemporaryDirectory(prefix="right43-") as temp:
        for mode in {mode for mode, _, _ in rows}:
            src = (
                (HERE / "right43.cpp").read_text()
                if mode == "reverse"
                else source(mode != "paired", mode == "cone")
            )
            build(src, Path(temp) / mode)

        def run(row):
            mode, args, counters = row
            output = subprocess.check_output(
                [Path(temp) / mode, "1", *args], cwd=HERE, text=True
            ).split()
            assert output == ["PASS", *counters], (mode, args, output)
            print("REPLAY", mode, *args[:4], flush=True)

        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(run, rows))


def demo():
    """Toggle one test at a time on two boxes meeting the g=0 face."""
    src = source(sharp=True, cone=True).split("int main(")[0]
    cut = '#include "right43_gate.hpp"'
    assert src.count(cut) == 1
    src = "bool enabled;\n" + src.replace(cut, "if (enabled) {\n" + cut + "\n}")
    marker = '#include "right43_cone.hpp"'
    assert src.count(marker) == 1
    src = src.replace(marker, "if (use_cone) {\n" + marker + "\n}")
    src = src.replace(
        '#include "right43_sharp.hpp"',
        'if (use_sharp) {\n#include "right43_sharp.hpp"\n}',
    )
    src = "bool use_cone, use_sharp;\n" + src
    src += r"""
int main() {
  checkEnvironment();
  one::gd = one::qd = 512;
  one::lengthFactor = .315;
  one::wWeight = 16;
  one::qWeight = 1;
  one::low = 0;
  one::high = 1. / 1024;
  for (bool use : {false, true}) {
    enabled = use;
    one::Middle test;
    test.g0 = 1. / 1024;
    test.q0 = 697. / 1024;
    test.s = -66233. / 65536;
    test.t = 1163. / 65536;
    auto result = test.test(orderzero::Axis{
      I(0x1p-24, 0x1p-24), I(87. / 128 + 0x1p-24, 0x1p-24),
      I(0x1.7f8f5d7p-1, 0x1p-28)});
    assert(result == (use ? orderzero::HIT : orderzero::OPEN));
    assert(test.paired == int(use));
  }
  puts("PASS paired third-node criterion at the g=0 face");
  enabled = use_sharp = true;
  one::gd = one::qd = 4096;
  one::lengthFactor = .25;
  one::wWeight = 2140;
  one::qWeight = .625;
  one::high = 1. / 2048;
  for (bool use : {false, true}) {
    use_cone = use;
    one::Middle test;
    test.g0 = .5 / 4096;
    test.q0 = 2816.5 / 4096;
    test.s = -66589. / 65536;
    test.t = 1822. / 65536;
    auto result = test.test(orderzero::Axis{
      I(0x1p-29, 0x1p-29), I(0x1.600041ap-1, 0x1p-28),
      I(0x1.80159e7ffep-1, 0x1p-40)});
    assert(result == (use ? orderzero::HIT : orderzero::OPEN));
    assert(test.steps == (use ? 111 : 138));
  }
  puts("PASS fixed-Q terminal criterion at the g=0 face");
}
"""
    with tempfile.TemporaryDirectory(prefix="right43-demo-") as temp:
        exe = Path(temp) / "demo"
        build(src, exe)
        subprocess.run([exe], cwd=HERE, check=True)


def scalar_checks():
    """Rational checks for the two cap inequalities."""
    from fractions import Fraction as F

    b0, a0, u0 = F(9, 4), F(".21"), F(".2")
    assert 5 < b0 * b0 < 8
    assert 12 * b0 / (4 + b0 * b0) < 3
    assert 2 * u0 < b0 * a0 and 3 * u0 == F(".6")
    c = F(177, 32)
    assert F(10, 3) < c < 6 and 2 - (6 + c) / 9 > 0
    assert 3 * c - 10 - c * (4 + c) / 8 == F(31, 8192)
    for i in range(1, 32):
        p = F(i, 64)
        assert 0 < p < F(1, 2)
        assert 2 * b0 * b0 / (4 + b0 * b0) > 1
        assert 1 - F(4, 3) * p < 1 - p and 1 - 2 * p < (1 - p) ** 2
    print("PASS cap bounds")


def records():
    scalar_checks()
    matrix_check()
    matrix_check(True)
    reverse()
    _, cells = forward()
    assert cells == {(0, 86), (0, 87), (0, 88)}
    return cells


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--demo", action="store_true")
    parser.add_argument("--replay", choices=("sample", "all", "reverse", "forward"))
    opt = parser.parse_args()
    records()
    if opt.demo:
        demo()
    if opt.replay:
        right, left = reverse(), forward()[0]
        sample = [right[0], left[0], left[32], left[64]]
        choices = dict(sample=sample, all=right + left, reverse=right, forward=left)
        replay(choices[opt.replay], opt.jobs)


if __name__ == "__main__":
    main()
