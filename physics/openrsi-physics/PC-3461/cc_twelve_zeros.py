"""Check the separating function in CC_TWELVE_ZEROS.md and replay the cap tests."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from sympy import Rational, diff, expand, symbols

from cc_energy import audit, bounds, corner
from cc_minimum import audit as audit_minimum
from cc_minimum_extension import FLAGS, ROOT, parse as previous_parse

if not __debug__:
    raise RuntimeError("Enable assertions.")


def separating_function():
    r, p, E, h, z, u = symbols("R p E H Z u", real=True)
    B = r + 8 * r**3
    rb = Rational(1, 3)
    assert B.subs(r, rb) == Rational(17, 27) > Rational(5, 9)
    # D = p - B E. Substitute p = B E only after differentiating.
    D = p - B * E
    derivative = diff(D, p) * (r * p - z) + diff(D, r) * u - diff(D, E) * 2 * r * h * h
    assert (
        expand(
            derivative.subs(p, B * E)
            - ((r * B - diff(B, r) * u) * E - z + 2 * r * B * h * h)
        )
        == 0
    )
    assert expand((p * p + p * h + h * h) / 3 - h * h / 4 - (2 * p + h) ** 2 / 12) == 0
    a, H, e = F(".083"), F(".08"), F(1, 160)
    P = F(17, 27) * e
    zmax = (P * P + P * H + e) / 3
    c = F(".228")
    assert (1 - a) / 4 - zmax / 2 > c
    # Both differences are concave in x = R², so just check endpoints.
    for m, b in [(1, 0), (3, F(1, 4))]:
        assert -24 - 8 * m < 0
        for x in [F(0), F(1, 9)]:
            assert (1 + 24 * x) * (c - x) > m * (x + 8 * x * x) - b
    assert F.from_float(0.334) > F(1, 3)
    assert F.from_float(0.5251) > F(".525")
    assert F.from_float(0.00626) > e
    assert 3 - a - 2 * (1 + H + e) / 3 > 2
    assert F(".85") * 23 - F(".525") / (2 * F(".99")) > 6 * F(22, 7)
    print("PASS shared cut, pointwise exclusions and six oscillations")


def rows():
    src = ROOT / "cc_twelve_zeros.cpp"
    assert (
        sha256(src.read_bytes()).hexdigest()
        == "1c11a86c6153835a6cb9d668939e65b4e56fdab80a4f887c449924c7cdb9f0c6"
    )
    log = (ROOT / "cc_twelve_zeros_replay.txt").read_text().splitlines()
    results = {}
    total = [0] * 5
    for line in log:
        verdict, *rest = line.split()
        pair, i, *stats = map(int, rest)
        assert verdict == "PASS" and pair in (4, 5) and 1020 <= i < 1024
        assert (pair, i) not in results
        d, factor = (512, F(1, 2)) if pair == 4 else (2048, F(2))
        assert F(i, d) > F.from_float(0.12)
        for k in [i, i + 1]:
            assert F(k, d) * factor == F(k, 1024)
        boxes, accepted, signs, times, steps = stats
        assert boxes >= accepted > 0 and steps >= signs + times > 0 and times >= 0
        total = [x + y for x, y in zip(total, stats)]
        results[pair, i] = line
    assert F(1020, 1024) == F(255, 256)
    assert set(results) == {(p, i) for p in (4, 5) for i in range(1020, 1024)}
    assert total == [4424, 2176, 10603, 344, 2723648]
    print("PASS all eight cap sectors and totals", *total)
    return src, results


def verify(src, results, jobs):
    with TemporaryDirectory() as temp:
        exe = Path(temp) / "twelve"
        subprocess.run(["clang++", *FLAGS, str(src), "-o", str(exe)], check=True)

        def check(key):
            result = subprocess.check_output([exe, *map(str, key)], text=True)
            assert result == results[key] + "\n", key
            return result

        with ThreadPoolExecutor(jobs) as workers:
            for result in workers.map(check, sorted(results)):
                print(result, end="", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    audit_minimum(ROOT)
    previous_parse(False)
    bounds()
    corner()
    audit("cc_energy")
    audit("cc_confined")
    separating_function()
    src, results = rows()
    if args.replay:
        verify(src, results, args.jobs)
