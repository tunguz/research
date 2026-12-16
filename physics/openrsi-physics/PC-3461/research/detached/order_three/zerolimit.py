"""Replay the order-three reverse shots and descent comparison. See zerolimit.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import ceil, floor, sqrt
from pathlib import Path
import subprocess
import sys
import tempfile

from middle import FLAGS

HERE = Path(__file__).resolve().parent


def constants():
    g, h, m = F(".955"), F(1, 64), F(".8")
    assert F("1.77") ** 2 / 4 < 6 * m - 4
    assert (F("2.35") ** 2 + 4) / 12 < m
    assert h / F(".72") ** 3 < 2 * (1 - g)
    assert h / g**3 < F(".018") < F(".02")
    assert 24 * g - 16 > 3 * F("1.5") ** 2
    assert 24 * g - 16 - F(".36") > F("6.5") > F("2.5") ** 2
    assert F("32.5") - 35 * g + F(35, 16) * F(".36") < 0
    assert (4 + F(".6") ** 2 / 4 - 3 * m**2) / 6 < F(".362")
    assert F(".26") - F("2.4") / 10 == F(".02")


def descent(start):
    """Produce trial polygon vertices, checking every inequality over Q."""
    n, den = 4000, 10**9
    h, limit = F(1, 64), F(4, 5)
    R, u = F(3), F(0)
    j0 = start * n
    assert j0.denominator == 1
    for j in range(int(j0), 0, -1):
        g, l = F(j, n), F(j - 1, n)
        # The proposal calculation may round. Only the rational checks matter.
        x, y, z = float(R), float(u), float(g)
        a = n * 0.8 * z
        B = a * x - 2 + 6 * z
        r = F(ceil((sqrt(a * a + 2 * B) - a) * den) + 1, den)
        a = n * z
        B = x / 2 - a * y
        C = float(2 - 2 * g - h / l**3)
        v = F(floor((sqrt(B * B + 4 * a * C) - B) / (2 * a) * den) - 1, den)
        assert 0 < r < R and v > u
        assert 6 * g - 2 - r**2 / 2 + limit * g * n * (R - r) < 0
        assert 2 - 2 * g - h / l**3 - R * v / 2 - n * (v - u) * g * v > 0
        assert l > F(".26")
        if l < F(".362"):
            assert R < F("2.4")
        if start == F(".955") and g > limit:
            # r >= 3u + sqrt(24G-16+12u^2) gives strictly negative potential.
            D = 24 * l - 16 + 12 * u**2
            need = 8 * g - F(8, 7) - D - 9 * u**2
            assert D > 0 and (need < 0 or need**2 < 36 * u**2 * D)
        if v >= limit:
            print("PASS descent from", start, "to", l, "in", int(j0) - j + 1, "panels")
            return
        u, R = v, r
    raise AssertionError("incomplete descent")


def check(name, jobs, records_only):
    rows = (HERE / (name + ".txt")).read_text().splitlines()
    seen = set()
    data = []
    for line in rows:
        tag, *fields = line.split()
        assert tag == "PASS"
        row = tuple(map(int, fields))
        data.append(row)
        (
            i,
            h,
            j,
            k,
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
        ) = row
        assert 0 <= i < h <= 64 and 0 <= j < k <= 86
        assert min(row) >= 0 and roots == 56 * (h - i) * (k - j)
        assert roots + splits == bound + escape + node + end + hit
        assert gates == hit and states <= 200 * (roots + 2 * splits)
        if name == "zerolimit_rev":
            assert hit == 0 and depth <= 35
        else:
            assert depth <= 27
        assert 49 * 256 * 2**depth < 2**53
        for a in range(i, h):
            for b in range(j, k):
                assert (a, b) not in seen
                seen.add((a, b))
    assert len(seen) == 64 * 86
    if not records_only:
        with tempfile.TemporaryDirectory() as tmp:
            exe = str(Path(tmp) / name)
            subprocess.run(
                ["clang++", *FLAGS, name + ".cpp", "-o", exe], cwd=HERE, check=True
            )

            def replay(row):
                command = [exe, "1", *map(str, row[:4])]
                line = subprocess.check_output(command, text=True, cwd=HERE)
                assert line.split() == ["PASS", *map(str, row)], (row, line)

            with ThreadPoolExecutor(jobs) as pool:
                list(pool.map(replay, data))
    print(
        "PASS",
        name,
        "records" if records_only else "replay",
        len(rows),
        "panels",
        sum(r[4] + r[5] for r in data),
        "leaves",
        sum(r[12] for r in data),
        "states",
        sum(r[13] for r in data),
        "quadratic cuts, max depth",
        max(r[11] for r in data),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--records-only", action="store_true")
    args = parser.parse_args()
    assert args.jobs > 0
    constants()
    descent(F(".72"))
    descent(F(".955"))
    subprocess.run([sys.executable, "-B", "zerovalley.py"], cwd=HERE, check=True)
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
    for name in ("zerolimit", "zerolimit_rev"):
        check(name, args.jobs, args.records_only)
