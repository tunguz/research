"""Validate the additional sectors in CC_MINIMUM_EXTENSION.md.

Supply --replay for fresh all-order enclosures. The optional --seven
reruns the extra successful order-seven probes only.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cc_minimum import (
    audit as audit_minimum,
    check_parameters,
    comparison,
    cuts,
    energy_blocks,
    identities,
    maximum_principle,
)
from cc_order_six import corrected_phase, rates

if not __debug__:
    raise RuntimeError("Use assertions.")

ROOT = Path(__file__).resolve().parent
STOP = 236
FLAGS = "-std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread".split()

# Replace just the scheduling code. Use the original test, with a larger
# work budget per sector, and exact dyadic angles in the new range.
DRIVER = r"""} // namespace cc_minimum


int main(int argc, char **argv) {
  using namespace cc_minimum;
  checkEnvironment();
  if (argc != 3)
    return 2;
  int pair = std::atoi(argv[1]), i = std::atoi(argv[2]);
  assert((pair == 4 || pair == 5) && i >= 224 && i < 256);
  int d = pair == 4 ? 128 : 512;
  I t((i + .5) / d, .5 / d);
  assert(t.x - t.r == double(i) / d && t.x + t.r == double(i + 1) / d);
  I r = pair == 4 ? I(4, 4) : I(32, 32);
  Sector s{};
  s.pair = pair;
  bool ok = s.run(r, t);
  std::printf("%s %d %d %ld %ld %ld %ld\n", ok ? "PASS" : "FAIL",
              pair, i, s.calls, s.accepted, s.transfers, s.steps);
  return !ok;
}
"""


def source():
    original = (ROOT / "cc_minimum.cpp").read_text()
    worker, _ = original.split("int mainTest()")
    assert worker.count("36000000") == 1
    source = (worker.replace("36000000", "95000000") + DRIVER).encode()
    assert (
        sha256(source).hexdigest()
        == "df99461a724286c600048b2efcd477eaf6174bb61d61c71e04330c43af2d9449"
    )
    return source


def parse(seven):
    log = "cc_order_seven_trials.txt" if seven else "cc_minimum_extension_replay.txt"
    seen = set()
    rows = {}
    for line in (ROOT / log).read_text().splitlines():
        verdict, *data = line.split()
        pair, i, *stats = map(int, data)
        assert pair in (4, 5) and 224 <= i < 256 and (pair, i) not in seen
        seen.add((pair, i))
        d, factor = (128, F(1, 2)) if pair == 4 else (512, F(2))
        assert F(1, 2 * d) <= F(1, 256)
        assert F(i, d) * factor == F(i, 256)
        assert F(i + 1, d) * factor == F(i + 1, 256)
        if seven:
            assert stats.pop(0) == d
            if verdict == "FAIL":
                # Unresolved, never included in a certificate.
                continue
        calls, propagated, event, steps = stats
        assert verdict == "PASS" and calls >= propagated > 0 and steps >= event >= 0
        rows[(pair, i)] = line
    if not seven:
        assert sum(int(row.split()[-1]) for row in rows.values()) == 516053016
        assert set(rows) == {(pair, i) for pair in (4, 5) for i in range(224, STOP)}
        assert F(224, 256) == F(7, 8) and F(STOP, 256) == F(59, 64)
    else:
        assert set(rows) == SEVEN and len(seen) == 31
    print(
        f"PASS {len(rows)} verified rows in {log}, {len(seen) - len(rows)} inconclusive rows excluded"
    )
    return rows


def verify(src, rows, seven, jobs):
    with TemporaryDirectory() as temp:
        path = Path(temp) / "sectors.cpp"
        path.write_bytes(src)
        exe = path.with_suffix("")
        subprocess.run(
            ["clang++", *FLAGS, "-I", str(ROOT), str(path), "-o", str(exe)], check=True
        )

        def check(key):
            pair, i = key
            args = [str(exe), str(pair), str(i)]
            if seven:
                args.append("128" if pair == 4 else "512")
            result = subprocess.run(args, check=True, text=True, capture_output=True)
            assert result.stdout.strip() == rows[key], key
            print(result.stdout, end="", flush=True)

        with ThreadPoolExecutor(jobs) as workers:
            list(workers.map(check, sorted(rows)))


SEVEN = {
    (4, 224),
    (4, 226),
    (4, 228),
    (4, 230),
    (4, 232),
    (4, 234),
    (5, 224),
    (5, 226),
    (5, 228),
    (5, 230),
    (5, 232),
    (5, 234),
    (5, 238),
    (5, 239),
    (5, 250),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--seven", action="store_true")
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    identities()
    maximum_principle()
    energy_blocks()
    cuts()
    comparison()
    check_parameters()
    audit_minimum(ROOT)
    src = source()
    rows = parse(False)
    corrected_phase()
    rates()
    assert F(9000, 400) - F(".821") / (2 * F(24, 25)) > 7 * F(22, 7)
    seven = (ROOT / "cc_order_seven.cpp").read_bytes()
    assert (
        sha256(seven).hexdigest()
        == "512aa92ff2c4d8aa010bc73ba32c10c6d8b804da75ac9a45be71080f55959788"
    )
    trials = parse(True)
    if args.replay:
        verify(src, rows, False, args.jobs)
    if args.seven:
        verify(seven, trials, True, args.jobs)


if __name__ == "__main__":
    main()
