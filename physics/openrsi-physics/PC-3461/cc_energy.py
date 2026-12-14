"""Audit CC_ENERGY.md. Use --replay to run both strict interval calculations."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from sympy import Rational, symbols

from cc_minimum import audit as audit_minimum, energy_blocks, check_parameters
from cc_minimum_extension import FLAGS, ROOT, parse as previous_parse

if not __debug__:
    raise RuntimeError("Enable assertions.")

DIGESTS = {
    "cc_energy": "c95e2fc90ceea43fce6267ec4233e186cfc979549796de4074dc7d9fa6075764",
    "cc_confined": "4e24984d87a7dc6cfe0187f2281500ceb48a6988de533af1461774248b3b6cf7",
}


def bounds():
    energy_blocks()
    check_parameters()
    for j in range(236, 256):
        b = F(6 * (256 - j), 1024)
        assert F(256 - j, j) ** 2 < b
        assert b / (1 - F(1, 16)) == F(256 - j, 160)
    assert F(1, 4) / (F(1, 2) + F(1, 4) ** 2) > F(1, 4)
    assert F(2) * F(1, 4) ** 2 / 2 == F(1, 16)
    a, h, E = F(".18"), F(".16"), F(1, 40)
    assert h**2 > E and a * a / (1 + a) > E
    assert 6 - h / 2 > F(9, 2)
    assert 3 - a - 4 * h - 2 * h * h > 2
    cap = F(".1")
    z = (cap**2 + cap * h + E) / 3
    assert z == F(".017") and cap - 2 * z > F(".06")
    assert (1 - a) / 4 - F(1, 16) - z / 2 > F(1, 8)
    rate = (cap + h) / 3
    assert (F(1, 4) - rate) * F(".06") > E / 3
    assert (E**2 + E * h + E) / 3 < F(".01")
    assert (E + h) / 3 < F(".062") < F(1, 6)
    assert (1 - a) / 4 - F(".01") / 2 == F(".2") > F(1, 3) ** 2
    r = symbols("r")
    b = 1 - 2 * r + 2 * r**2
    assert b.subs(r, Rational(1, 3)) == Rational(5, 9)
    assert 2 * F(5, 9) * F(1, 3) >= F(1, 3)
    poly = (
        (3 * r - Rational(".062")) * b
        + (2 - 4 * r) * (Rational(".2") - r**2)
        - Rational(1, 3)
    )
    assert (
        poly.expand()
        == Rational(".4")
        - Rational(".062")
        - Rational(1, 3)
        + Rational("2.324") * r
        - Rational("8.124") * r**2
        + 10 * r**3
    )
    assert F(".4") - F(".062") > F(1, 3)
    assert F("8.124") ** 2 < 40 * F("2.324")
    assert (1 + a) / 4 - F(".6") ** 2 + F(".6") * cap < 0
    assert 3 - a - 2 * (1 + h + E) / 3 > 2
    assert F(2, 160) < F.from_float(0.013) < F(3, 160)
    assert F.from_float(0.60001) > F(3, 5)
    assert F(".08") ** 2 > F(1, 160)
    assert F(".083") ** 2 / F("1.083") > F(1, 160)
    print("PASS energy and shape comparisons")


def corner():
    a, H, E = F(".083"), F(".08"), F(1, 160)
    r, c, omega = F(".525"), F(".275"), F(".99")
    assert (1 + a) / 4 + F(".6") * E == F(".2745") < c < r * r
    assert omega - c / (2 * omega) > F(".85")
    assert (1 - a - r**2 / 4) / omega > F(".85")
    assert 3 - a - 2 * (1 + H + E) / 3 > 2
    rate, shift = F(".552"), F(".61")
    assert r + H / 3 < rate and rate * shift > F(1, 3)
    assert 1 / (1 + 1 / (3 * rate)) / (1 + shift) > F(".38")
    assert 2 * a / (3 * (1 - a)) < F(".061")
    assert F(".969") ** 2 < F(".939")
    assert 1 / (2 * F(".969") - r) < F(".71")
    assert F(".061") < a * F(".939")
    assert a * (1 + r * F(".71")) < F(".115")
    assert F("1.42") * c + F("1.115") ** 2 / (4 * F("1.42")) < F(".61")
    assert F(255, 256) ** 2 * F(".38") > F(".61") ** 2
    assert (rate + F(".61")) * F(22, 7) / (2 * F("1.7")) < F("1.075")
    assert (1 - F("1.075") * 8 / 8192) ** (-8192) < F(".61") * 9000
    print("PASS fixed-order corner exclusion, f < 8999/9000 at order seven")


def audit(name):
    assert sha256((ROOT / (name + ".cpp")).read_bytes()).hexdigest() == DIGESTS[name]
    energy = name == "cc_energy"
    lines = (ROOT / (name + "_replay.txt")).read_text().splitlines()
    rows = {}
    steps = 0
    for pair, d, factor in ((4, 128, F(1, 2)), (5, 512, F(2))):
        left = F(59, 64)
        stats = [0] * 4
        for sector in range(236, 256 if energy else 255):
            parts = 1 if energy else {253: 8, 254: 16}.get(sector, 1)
            assert F(1, 2 * d * parts) <= F(1, 256)
            for sub in range(parts):
                i = parts * sector + sub
                assert F(i, d * parts) * factor == left
                left = F(i + 1, d * parts) * factor
                assert F(sector, 256) < left <= F(sector + 1, 256)
                line = lines.pop(0)
                assert line.startswith(f"PASS {pair} {i} ")
                vals = list(map(int, line.split()[3:]))
                boxes, propagated, event, trials = vals
                assert boxes >= propagated > 0 and trials >= event >= 0
                stats = [x + y for x, y in zip(stats, vals)]
                rows[pair, sector, sub] = line
        assert left == (1 if energy else F(255, 256))
        if energy:
            c, a, e, s = stats
            assert lines.pop(0) == (
                f"PASS all orders pair {pair}, 20 sectors, {c} boxes visited, "
                f"{a} propagated, {e} energy stops, {s} trial steps."
            )
        steps += stats[-1]
        print(f"PASS {name} pair {pair}, boxes / propagated / events / steps", *stats)
    assert not lines
    assert (len(rows), steps) == ((40, 5955333) if energy else (82, 172466587))
    return rows


def replay(rows, jobs):
    with TemporaryDirectory() as folder:

        def compile_source(name):
            exe = Path(folder) / name
            subprocess.run(
                ["clang++", *FLAGS, str(ROOT / (name + ".cpp")), "-o", str(exe)],
                check=True,
            )
            return exe

        result = subprocess.run(
            [compile_source("cc_energy")], check=True, capture_output=True
        )
        assert result.stdout == (ROOT / "cc_energy_replay.txt").read_bytes()
        print("PASS reproduced energy sweep", flush=True)
        exe = compile_source("cc_confined")

        def run(key):
            result = subprocess.run(
                [exe, *map(str, key)], check=True, capture_output=True, text=True
            )
            assert result.stdout == rows[key] + "\n", key
            print(result.stdout, end="", flush=True)

        with ThreadPoolExecutor(jobs) as workers:
            list(
                workers.map(
                    run, sorted(rows, key=lambda key: -int(rows[key].split()[-1]))
                )
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    audit_minimum(ROOT)
    previous_parse(False)
    bounds()
    corner()
    audit("cc_energy")
    confined = audit("cc_confined")
    if args.replay:
        replay(confined, args.jobs)
