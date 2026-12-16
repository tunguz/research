"""Stronger descending-trajectory comparisons for the first-node test."""

from fractions import Fraction as F
from math import ceil, floor, nextafter, inf, sqrt
from pathlib import Path
import subprocess
import tempfile

import middle

HERE = Path(__file__).resolve().parent
H = F(3, 128)


def descent(high):
    n, den = 4000, 10**9
    limit = F(4, 5)
    R, u = F(3), F(0)
    start = F(".955") if high else F(".70")
    j0 = start * n
    assert j0.denominator == 1
    for j in range(int(j0), 0, -1):
        g, l = F(j, n), F(j - 1, n)
        # Trial vertices only. All contacts checked over the rationals.
        x, y, z = float(R), float(u), float(g)
        a = n * 0.8 * z
        B = a * x - 2 + 6 * z
        r = F(ceil((sqrt(a * a + 2 * B) - a) * den) + 1, den)
        a = n * z
        B = x / 2 - a * y
        C = 2 - 2 * g - H / l**3
        if 3 * u >= R:
            C = max(C, 4 * l - 2 + 3 * u**2)
        v = F(floor((sqrt(B * B + 4 * a * float(C)) - B) / (2 * a) * den) - 1, den)
        assert 0 < r < R and v > u
        assert 6 * g - 2 - r**2 / 2 + limit * g * n * (R - r) < 0
        assert C - R * v / 2 - n * (v - u) * g * v > 0
        if l < F(".362"):
            assert R < F("2.4") and l - R / 10 > F(".02")
        if high and g > F(".73"):
            D = 24 * l - 16 + 12 * u**2
            need = 8 * g - F(8, 7) - D - 9 * u**2
            assert D > 0 and (need < 0 or need**2 < 36 * u**2 * D)
        if v >= limit:
            print(
                "PASS strengthened descent from",
                start,
                "to",
                l,
                "in",
                int(j0) - j + 1,
                "panels",
            )
            return
        u, R = v, r
    raise AssertionError("incomplete descent")


def source():
    s = (HERE / "zerolimit_rev.cpp").read_text()
    s = s.replace("to its third node.", "before its second node.").replace(
        "See zerolimit.md.", "See first43.md."
    )
    assert s.count("1. / 256") == 1 and s.count(".015625") == 2
    assert F(0.0234375) == H
    s = s.replace("1. / 256", "1. / 1024").replace(".015625", ".0234375")
    assert s.count("G.lo() > .72") == s.count("G.hi() < .8 &&") == 1
    s = s.replace("G.lo() > .72", "G.lo() > .70").replace(
        "G.hi() < .8 &&", "G.hi() < .73 &&"
    )
    assert s.count("if (nv >= 3)") == 1
    s = s.replace("if (nv >= 3)", "if (nv >= 2)")
    # Only use a strict sample before node two. No final-lobe tests.
    a = s.index("          if (nv == 2 &&")
    b = s.index("        }\n        if (r.r", a)
    s = s[:a] + s[b:]
    assert s.count("if (nv >= 2)\n            return OPEN;") == 1
    return s


def check(replay):
    for threshold in (".70", ".73", ".955", "1.22"):
        x = float(threshold)
        assert F(nextafter(x, -inf)) < F(threshold) < F(nextafter(x, inf))
    assert F(0.67) > F(2, 3)
    assert 15 * F(0.81) ** 2 < F("3.14") ** 2
    assert (4 + F(".6") ** 2 / 4 - 3 * F(".8") ** 2) / 6 < F(".362")
    assert H / F(".70") ** 3 < 2 * (1 - F(".955"))
    assert 4 - 3 * H / F(".955") ** 3 > 0
    assert F("32.5") - 35 * F(".955") < 0
    source()
    descent(False)
    descent(True)
    record = (HERE / "first43_reverse.txt").read_text().split()
    assert record[0] == "PASS"
    i, a, j, b, roots, splits, bound, escape, node, end, hit, depth, states, gates = (
        map(int, record[1:])
    )
    assert (i, a, j, b) == (0, 64, 0, 86)
    assert min(map(int, record[1:])) >= 0 and roots == 64 * 86 * 56
    assert roots + splits == bound + escape + node + end
    assert gates == hit == 0 and 49 * 256 * 2**depth < 2**53
    assert states <= 200 * (roots + 2 * splits)
    assert (roots + splits, states, depth) == (375265, 5952163, 32)
    if replay:
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / "rev"
            subprocess.run(
                ["clang++", *middle.FLAGS, "-x", "c++", "-", "-o", exe],
                cwd=HERE,
                check=True,
                input=source(),
                text=True,
            )
            got = subprocess.check_output([exe, "1", *record[1:5]], text=True)
            assert got.split() == record
    print(
        "PASS before second reverse node,",
        roots + splits,
        "leaves,",
        states,
        "states, depth",
        depth,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check(True)
