"""Check the order-eleven C–C exclusion. Pass --replay to rerun both sweeps."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cc_energy import audit, bounds, corner
from cc_minimum import audit as audit_minimum
from cc_minimum_extension import FLAGS, ROOT, parse as previous_parse
from cc_twelve_zeros import rows, separating_function

if not __debug__:
    raise RuntimeError("Enable assertions.")

# Additional exclusions proved for f >= 255/256 in CC_ORDER_ELEVEN.md.
EXCLUSIONS = """      if ((R.lo() > .52501 && p.hi() < 1) || (R.hi() < -.52501 && p.lo() > -1))
        return true;
      if (L.lo() > .5 && ((R.lo() > 0 && p.hi() < 1 && p.lo() > 0) ||
                          (R.hi() < 0 && p.lo() > -1 && p.hi() < 0))) {
        I E = sq(H) + sq(a) / I(std::min(1., L.lo()));
        if (p.lo() > E.hi() || p.hi() < -E.hi())
          return true;
      }

"""


def modified(name, changes):
    s = (ROOT / name).read_text()
    for old, new in changes:
        assert s.count(old) == 1, old
        s = s.replace(old, new)
    return s


def sources():
    radial = modified(
        "cc_confined.cpp",
        [
            ("      // The shape lemma", EXCLUSIONS + "      // The shape lemma"),
            ("sector >= 236 && sector <= 254", "sector == 255 && sub < 16"),
            ("sector == 254 ? 16 : sector == 253 ? 8 : 1;", "32;"),
        ],
    )
    count = modified(
        "cc_twelve_zeros.cpp",
        [
            ("Six zeros of L - 1", "Six zeros of H"),
            ("CC_TWELVE_ZEROS.md", "CC_ORDER_ELEVEN.md"),
            (
                "Pair 4 starts negative, pair 5 positive.",
                "H starts positive in pair 4, negative in pair 5.",
            ),
            ("(changes % 2 == 0) == (pair == 4)", "(changes % 2 == 0) == (pair == 5)"),
            (
                "wantPositive ? a.lo() > 0 : a.hi() < 0",
                "wantPositive ? H.lo() > 0 : H.hi() < 0",
            ),
            ("i < 140", "i < 180"),
            (
                "maximum(radius) > .044 ||",
                """maximum(radius) > .044 ||
          (changes == 5 && R.mag() < .3 && p.mag() < .001 && R.r > .0075) ||""",
            ),
            ("dt = .0625;", "dt = (R.x > -.19 && R.x < .19 ? .03125 : .0625);"),
            ("argc != 3", "argc != 4"),
            (
                """  assert((pair == 4 || pair == 5) && 1020 <= i && i < 1024);
  int d = pair == 4 ? 512 : 2048;""",
                """  int n = std::atoi(argv[3]);
  assert((pair == 4 || pair == 5) && (n == 2048 || n == 16384 || n == 65536));
  assert(512 * i >= 511 * n && i < n);
  int d = pair == 4 ? n / 2 : 2 * n;""",
            ),
        ],
    )
    return {"radial": radial, "count": count}


def tasks():
    for pair in (4, 5):
        for sub in range(16):
            yield ("radial", pair, 255, sub)
        for n, lo, hi in [
            (65536, 65408, 65412),
            (16384, 16353, 16360),
            (2048, 2045, 2048),
        ]:
            for i in range(lo, hi):
                yield ("count", pair, i, n)


def verify(src, jobs, expected=None):
    with TemporaryDirectory() as folder:
        for name, s in src.items():
            path = Path(folder) / (name + ".cpp")
            path.write_text(s)
            subprocess.run(
                [
                    "clang++",
                    *FLAGS,
                    "-I",
                    str(ROOT),
                    str(path),
                    "-o",
                    str(path.with_suffix("")),
                ],
                check=True,
            )

        def run(key):
            name, *args = key
            out = subprocess.check_output(
                [Path(folder) / name, *map(str, args)], text=True
            )
            row = out.strip()
            assert out == row + "\n" and row.startswith("PASS ")
            if expected is not None:
                assert row == expected[key], key
            print(row, flush=True)

        with ThreadPoolExecutor(jobs) as pool:
            list(
                pool.map(
                    run,
                    sorted(
                        tasks(), key=lambda k: (k[0] == "radial", k[3]), reverse=True
                    ),
                )
            )


def margins():
    # If 0<=p<=1 and R>0 then G>1/3, so p<E by the central estimate.
    assert F.from_float(0.52501) > F(".525")
    assert 3 - F(".083") - 2 * (1 + F(".08") + F(1, 160)) / 3 > 2
    # On each side of the common point the duration test forces six H zeros.
    assert F(".85") * 23 - F(".525") / (2 * F(".99")) > 6 * F(22, 7)


def expected_rows(src):
    log = (ROOT / "cc_order_eleven_replay.txt").read_text().splitlines()
    for name, s in src.items():
        assert log.pop(0) == name + " " + sha256(s.encode()).hexdigest()
    assert len(log) == len(list(tasks())) == 60
    saved = {}
    pairs = {4: F(255, 256), 5: F(255, 256)}
    totals = {"radial": [0] * 4, "count": [0] * 5}
    for key, line in zip(tasks(), log):
        name, pair, k, j = key
        if name == "radial":
            assert k == 255 and 0 <= j < 16
            i, n = k * 32 + j, 8192
            assert F(1, 160) < F(".013")
        else:
            i, n = k, j
            assert F(i, n) >= F(511, 512)
        assert F(i, n) == pairs[pair]
        d, factor = (n // 2, F(1, 2)) if pair == 4 else (2 * n, F(2))
        assert n & (n - 1) == 0 and F(i, d) > F.from_float(0.12)
        for end in [i, i + 1]:
            assert F(end, d) * factor == F(end, n)
        pairs[pair] = F(i + 1, n)
        status, q, index, *vals = line.split()
        assert status == "PASS" and (int(q), int(index)) == (pair, i)
        stats = list(map(int, vals))
        assert len(stats) == len(totals[name]) and all(x >= 0 for x in stats)
        assert stats[0] >= stats[1] > 0 and stats[-1] >= sum(stats[2:-1])
        totals[name] = [x + y for x, y in zip(totals[name], stats)]
        assert key not in saved
        saved[key] = line
    assert pairs == {4: 1, 5: 1}
    for name, total in totals.items():
        print("PASS", name, "totals", *total)
    return saved


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=5)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    audit_minimum(ROOT)
    previous_parse(False)
    bounds()
    corner()
    audit("cc_energy")
    audit("cc_confined")
    separating_function()
    rows()
    margins()
    src = sources()
    expected = expected_rows(src)
    if args.replay:
        verify(src, args.jobs, expected)
