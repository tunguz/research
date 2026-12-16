"""Order-three derivative cover from g=0 for 75 <= 128q <= 86. See center43.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from math import nextafter
from pathlib import Path
import subprocess
import sys
import tempfile

import flux
import lowhigh
import middle
import zerolimit_patch

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

HERE = Path(__file__).resolve().parent
CEILINGS = {1024: ".0009765625", 2048: ".00048828125", 4096: ".000244140625"}
COLUMNS = range(75, 86)


def source(mode):
    """The opposite-end gate and refined trial tilts on the strong high-q solver."""
    src = zerolimit_patch.gate(lowhigh.source("strong"))
    gate = (HERE / "zerolimit_gate.hpp").read_text()
    assert gate.count("return HIT;") == 1
    for old, new in (
        ("double h = 1. / 32768;", "double h = 1. / 1048576;"),
        (
            "estimate(g + h, q) - estimate(g - h, q)",
            "estimate(g + 2*h, q) - estimate(g, q)",
        ),
        ("i < 40;", "i < 48;"),
        ("65536.", "16777216."),
        ("namespace one {", "namespace one {\nstd::atomic<long> gates{0};"),
        (
            '#include "zerolimit_gate.hpp"',
            gate.replace("return HIT;", "return ++gates, HIT;"),
        ),
        ("  fflush(stdout);", '  printf("GATES %ld\\n",gates.load()); fflush(stdout);'),
    ):
        assert src.count(old) == (2 if old == "65536." else 1), old
        src = src.replace(old, new)
    # The exponent guard applies to each coordinate separately, even in deep boxes.
    assert "assert(x.r >= 0x1p-45);" in src and 49 * 2**46 < 2**53
    if mode == "dichotomy":
        old = "if (leftCut && G.lo() > .8 && r.hi() < -1.9)"
        assert src.count(old) == 1
        src = src.replace(
            old,
            "if (leftCut && ((G.lo() > .8 && r.hi() < -1.9) || (G.lo() > .67 && r.hi() < -2.375)))",
        )
    elif mode == "radial":
        # This fixed-K direction is regular near q=2/3. It cannot use the
        # opposite-axis comparison, whose quadratic form requires chi.
        old = (
            "-g / 16, -3 * q * (1 - q) / 16,\n"
            "                                   (2 - 3 * q) * w / 16"
        )
        assert src.count(old) == 1
        src = src.replace(old, "g / 16, I(0), -w / 32")
        mark = gate.replace("return HIT;", "return ++gates, HIT;") + "\n"
        assert src.count(mark) == 1
        src = src.replace(mark, "")
    else:
        assert mode == "chi"
    return src


def reverse_source():
    src = (HERE / "zerolimit.cpp").read_text()
    for old, new in (
        ("1. / 256;", "1. / 2048;"),
        ("G.hi() < .8", "G.hi() < .8 && r.hi() < 2.375"),
    ):
        assert src.count(old) == 1
        src = src.replace(old, new)
    return src


def reverse(replay=False):
    """First reverse node with the alternative high-b condition."""
    assert Q(0.67) > Q(2, 3)
    assert Q(2.375) == Q(19, 8)
    assert 2 + Q(19, 8) ** 2 / 2 > 6 * Q(0.8)
    # The binary64 high threshold in G.hi() < .8 leaves no gap:
    # the preceding representable double is below the rational 4/5.
    assert Q(nextafter(0.8, 0.0)) < Q(4, 5) < Q(0.8)
    tag, *data = (HERE / "center43_reverse.txt").read_text().split()
    assert tag == "PASS" and data[:4] == ["0", "64", "0", "86"]
    roots, splits, bound, escape, node, cap, hit, depth, states, gates = map(
        int, data[4:]
    )
    assert min(map(int, data)) >= 0 and roots == 56 * 64 * 86
    assert roots + splits == bound + escape + node + cap + hit
    assert gates == hit and depth <= 27 and 49 * 256 * 2**depth < 2**53
    assert 0 < states <= 200 * (roots + 2 * splits)
    src = reverse_source()
    if replay:
        with tempfile.TemporaryDirectory(prefix="center43-reverse-") as temp:
            exe = Path(temp) / "reverse"
            subprocess.run(
                ["clang++", *middle.FLAGS, "-x", "c++", "-", "-o", exe],
                input=src,
                text=True,
                cwd=HERE,
                check=True,
            )
            out = subprocess.check_output([exe, "1", *data[:4]], text=True, cwd=HERE)
            assert out.split() == ["PASS", *data]
    print(
        f"PASS center43 reverse {'replay' if replay else 'record'}, {roots+splits} leaves, "
        f"{gates} comparisons, {states} states",
        flush=True,
    )


def inputs(name="center43.txt"):
    for line in (HERE / name).read_text().splitlines():
        mode, den, j, m, n, h, w, qw, gates, *data = line.split()
        den = int(den)
        assert den in CEILINGS and Q(float(CEILINGS[den])) == Q(1, den)
        assert mode in ("chi", "radial", "dichotomy")
        assert mode != "dichotomy" or den >= 2048
        j, m, n, gates = map(int, (j, m, n, gates))
        assert j in COLUMNS and (mode != "radial" or gates == 0)
        for k in (m, n):
            assert 16 <= k <= 2**16 and k & (k - 1) == 0
        assert Q(1, 2 * m) + Q(1, 2 * n) <= Q(1, 16)
        assert 0 < Q(float(h)) <= Q(0.37)
        assert 0 < Q(float(w)) <= 2**16 and 0 < Q(float(qw)) <= 8
        a, b, c, d, roots, splits, bound, escape, node, cap, hit, depth, states = map(
            int, data
        )
        assert 0 <= a < b <= m and j * n <= c < d <= (j + 1) * n
        assert min(map(int, data)) >= 0 and roots == 56 * (b - a) * (d - c)
        assert roots + splits == bound + escape + node + cap + hit
        assert (
            0 <= gates <= hit and depth <= 55 and states <= 200 * (roots + 2 * splits)
        )
        yield states, j, m, n, h, w, qw, mode, den, gates, data


def extra_inputs(extra):
    if isinstance(extra, (str, Path)):
        extra = [extra]
    for name in extra or ():
        yield from inputs(name)


def records(denominator=2048, extra=None):
    """Validate rational coverage and return the g ceiling for each j."""
    assert denominator in (2048, 4096)
    assert 75 * 53 > 86 * 42
    assert 2 * Q(86 * 42, 128**2) * Q(11, 16) ** 2 > Q(5, 24)
    reverse()
    rows = list(inputs())
    if extra:
        rows.extend(extra_inputs(extra))
    rows = [r for r in rows if r[-3] <= denominator]
    for mode in {r[-4] for r in rows}:
        source(mode)
    ceilings = {}
    for j in COLUMNS:
        strips = []
        for _, k, m, n, *_, data in rows:
            if k == j:
                a, b, c, d = map(int, data[:4])
                strips.append((Q(c, n), Q(d, n), Q(a, 128 * m), Q(b, 128 * m)))
        edges = sorted({x for strip in strips for x in strip[:2]})
        assert edges[0] == j and edges[-1] == j + 1
        g = Q(1, 128)
        for left, right in zip(edges, edges[1:]):
            cursor = Q(0)
            for a, b in sorted(
                (a, b) for c, d, a, b in strips if c <= left and right <= d
            ):
                if extra:
                    assert a <= cursor
                else:
                    assert a == cursor
                cursor = max(b, cursor)
            g = min(g, cursor)
        assert g >= Q(1, 2**13)
        # Every candidate here has K/g > 5/24. Extend a strip that
        # already covers all possible g on the requested band.
        if Q(5, 24) * g >= Q(1, denominator):
            g = Q(1, 128)
        ceilings[j] = g
    assert ceilings[80] >= (Q(1, 128) if denominator == 4096 else Q(1, 4096))
    assert set(COLUMNS) - {78, 79, 80} <= {
        j for j, g in ceilings.items() if g == Q(1, 128)
    }
    # q(1-q) decreases on these columns. Bound each at its right edge.
    threshold = min(
        2 * Q((j + 1) * (127 - j), 128**2) * Q(11, 16) ** 2 * g
        for j, g in ceilings.items()
    )
    assert threshold > Q(7, 2**18)
    leaves = sum(int(x[4]) + int(x[5]) for *_, x in rows)
    hits = sum(int(x[-3]) for *_, x in rows)
    gates = sum(r[-2] for r in rows)
    depth = max(int(x[-2]) for *_, x in rows)
    states = sum(r[0] for r in rows)
    assert gates > 0
    print(
        f"PASS center43 through 1/{denominator}, {len(rows)} panels, {leaves} leaves, {hits} strict tests, "
        f"{gates} reverse comparisons, {states} states, depth {depth}",
        flush=True,
    )
    return ceilings


def bottom(extra=None):
    """Same ceilings on the smaller band, including any additional panels."""
    return records(4096, extra)


def compare():
    """One tilted box in column 79 on which the extra test is decisive."""
    src = source("dichotomy").split("int main(")[0]
    mark = "(G.lo() > .67 && r.hi() < -2.375)"
    assert src.count(mark) == 1
    src = "bool enabled;\n" + src.replace(mark, "(enabled && " + mark + ")")
    src += r"""
int main() {
  checkEnvironment();
  one::lengthFactor=.253;
  one::wWeight=780;
  one::qWeight=.625;
  one::low=0;
  one::high=1./2048;
  for (bool use : {false,true}) {
    enabled=use;
    one::Middle run;
    run.select(.5/4096,2528.5/4096);
    auto result=run.test(orderzero::Axis{
      I(0x1.3ffcp-13,0x1p-27), I(0x1.3c07bfp-1,0x1p-25), I(0x1.80baa3ffcp-1,0x1p-35)});
    assert(result == (use ? orderzero::HIT : orderzero::OPEN));
    assert(run.steps == (use ? 86 : 122) && one::gates.load() == int(use));
  }
  puts("PASS column 79 example, OPEN to HIT");
}
"""
    with tempfile.TemporaryDirectory(prefix="center43-compare-") as tmp:
        exe = Path(tmp) / "compare"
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
            cwd=HERE,
            input=src,
            text=True,
            check=True,
        )
        subprocess.run([exe], check=True)


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="center43-") as temp:
        rows = list(rows)
        for mode in {r[-4] for r in rows}:
            exe = Path(temp) / mode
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
                input=source(mode),
                text=True,
                cwd=HERE,
                check=True,
            )

        def run(row):
            _, j, m, n, h, w, qw, mode, den, gates, data = row
            out = subprocess.check_output(
                [
                    Path(temp) / mode,
                    "1",
                    *data[:4],
                    "0",
                    CEILINGS[den],
                    str(128 * m),
                    str(128 * n),
                    h,
                    w,
                    qw,
                ],
                text=True,
                cwd=HERE,
            )
            if out.split() != ["PASS", *data, "GATES", str(gates)]:
                raise RuntimeError(f"Different output at j={j}, {data[:4]}: {out}")

        with ThreadPoolExecutor(jobs) as pool:
            tasks = [pool.submit(run, row) for row in sorted(rows, reverse=True)]
            for i, t in enumerate(as_completed(tasks), 1):
                t.result()
                if i == len(tasks) or i % 10 == 0:
                    print(f"Replayed center43 {i}/{len(tasks)}", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4, choices=range(1, 33))
    p.add_argument("--records-only", action="store_true")
    p.add_argument("--extra", type=Path, action="append")
    opts = p.parse_args()
    flux.constants()
    for key in ("outer", "sides", "strip"):
        flux.records(key)
    lowhigh.checks()
    print("Through 1/2048, g up to", records())
    print("Through 1/4096, g up to", bottom(opts.extra))
    cmd = [sys.executable, "-B", "zerolimit.py", "--jobs", str(opts.jobs)]
    if opts.records_only:
        cmd.append("--records-only")
    subprocess.run(cmd, cwd=HERE, check=True)
    if not opts.records_only:
        reverse(replay=True)
        compare()
        rows = list(inputs())
        if opts.extra:
            rows.extend(extra_inputs(opts.extra))
        replay(rows, opts.jobs)
