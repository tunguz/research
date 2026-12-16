"""Order-three high-q panels below K=1/256. See lowhigh.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

import sympy as sp

import flux
import highq
import middle

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

HERE = Path(__file__).resolve().parent
UPPER = (".001953125", ".00390625")
BANDS = (flux.BOTTOM, UPPER)


def checks():
    """All-K entry for the weighted high-q inequalities."""
    highq.checks()
    assert tuple(Q(float(x)) for x in flux.BOTTOM) == (0, Q(1, 256))
    assert tuple(Q(float(x)) for x in UPPER) == (Q(1, 512), Q(1, 256))
    # First guard uses z=0 in the energy test. Every header b is at least 13/8.
    assert "stage == 7 && r.hi() <= -1.625" in source("strong")
    assert Q(1.625) == Q(13, 8)
    assert Q(13, 8) ** 2 > 2
    # Reverse the axis and normalize the slope. Wp and dp are W and Gxx
    # at the original right axis, with Qx = -sigma there.
    sigma, Qp = sp.symbols("sigma Qp", positive=True)
    dp, Wp = sp.symbols("dp Wp", nonzero=True)
    assert sp.cancel((-sigma) * (-sigma) / sigma**2) == 1
    assert sp.cancel((Qp / sigma**2) * (sigma**2 * dp) - Qp * dp) == 0
    assert (
        sp.simplify(
            (Qp / sigma**2) ** sp.Rational(3, 2) * (-(sigma**3) * Wp)
            + Qp ** sp.Rational(3, 2) * Wp
        )
        == 0
    )
    Waxis = sp.solve(-(sigma**3) * Wp + 10 * sigma**2 * dp / 3, Wp)[0]
    assert sp.cancel(sigma * Waxis / dp) == Q(10, 3)
    b, G, A, U = sp.symbols("b G A U")
    assert sp.expand(b**2 - 6 * G - Q(2, 3) * (1 + b**2 - 9 * G) - (b**2 - 2) / 3) == 0
    # Second guard uses B>0 and b>=9/4.
    B = 2 + b**2 / 2 - 6 * G
    assert sp.expand(-b * B + B.diff(b) * B + B.diff(G) * A) == -6 * A
    assert sp.expand((-b * A / 2 + U) + b * A / 2) == U
    j = 12 * b / (b * b + 4)
    assert sp.cancel(j.diff(b) - 12 * (4 - b * b) / (b * b + 4) ** 2) == 0
    rate = -10 + 5 * b * j / 2 - ((b * b + 4) / 12) * j * j
    assert sp.cancel(rate + 10 - 18 * b * b / (b * b + 4)) == 0
    assert Q(9, 4) ** 2 > 5
    assert sp.cancel(j.subs(b, sp.sqrt(8)) - sp.sqrt(8)) == 0
    assert -10 + Q(5, 2) * 8 - 8 == 2
    print("PASS all-K high-q entry, cap persistence and ratio barriers")


def source(mode):
    if mode == "standard":
        return highq.source(False)
    assert mode == "strong"
    h = (HERE / "highq.hpp").read_text()
    old = "(low >= 1. / 256 && b.lo() >= 1.64 && (4 + 3 * sq(b) - 27 * G).lo() > 0)"
    new = "(b.lo() >= 2.25 || (1 + sq(b) - 9 * G).lo() > 0)"
    assert h.count(old) == 1
    h = h.replace(old, new)
    src = highq.source(True)
    assert src.count('#include "highq.hpp"') == src.count("if (n >= 48)") == 1
    return src.replace('#include "highq.hpp"', h).replace(
        "if (n >= 48)", "if (n >= 55)"
    )


def inputs(name="lowhigh.txt", *, intervals=None, columns=None):
    rows = []
    strips = {}
    if intervals is None:
        intervals = BANDS
        if name == "lowtail.txt":
            intervals += ((".0009765625", ".00390625"),)
    for line in (HERE / name).read_text().splitlines():
        mode, i, j, g, q, h, w, qw, low, high, *data = line.split()
        i, j, g, q = map(int, (i, j, g, q))
        assert mode in ("standard", "strong")
        assert (low, high) in intervals
        if columns is None:
            assert i in (0, 1) and 83 <= j < 120 + i
        else:
            assert (i, j) in columns
        assert g in (2, 4, 8, 16, 32) and q in (2, 4, 8, 16, 32)
        assert Q(128, 256 * g) + Q(128, 256 * q) <= 1
        assert 0 < Q(float(h)) <= Q(0.37)
        assert 0 < Q(float(w)) <= 4096 and 0 < Q(float(qw)) <= 8
        a, b, c, d, roots, splits, bound, escape, node, cap, hit, depth, work = map(
            int, data
        )
        assert (a, b) == (i * g, (i + 1) * g)
        assert j * q <= c < d <= (j + 1) * q
        strips.setdefault((i, j, low, high), []).append((Q(c, q), Q(d, q)))
        assert roots == 56 * g * (d - c) and min(map(int, data)) >= 0
        assert bound + escape + node + cap + hit == roots + splits
        assert depth <= (55 if mode == "strong" else 48) and work <= 200 * (
            roots + 2 * splits
        )
        assert max(256 * g, 256 * q, 49 * 64) * 2**depth < 2**53
        rows.append((work, mode, i, j, g, q, h, w, qw, (low, high), data))
    for (i, j, low, high), panels in strips.items():
        edge = Q(j)
        for a, b in sorted(panels):
            assert a == edge < b
            edge = b
        assert edge == j + 1
    assert len({(i, j) for i, j, *_ in strips}) == len(strips)
    return rows


def strict_exclusions(rows):
    # Distinguish exclusion of matches from exclusion of angular criticality.
    tiny = flux.records("tiny")
    old = {(int(d[0]), int(d[2])) for _, _, d in tiny if int(d[-3]) == 0}

    def excluded(band):
        return {
            (i, j)
            for _, _, i, j, *rest, interval, d in rows
            if interval == band and int(d[-3]) == 0
        } - {
            (i, j)
            for _, _, i, j, *rest, interval, d in rows
            if interval == band and int(d[-3]) > 0
        }

    all_low = old | excluded(flux.BOTTOM)
    assert flux.rectangle(0, 2, 26, 28) | flux.rectangle(0, 2, 118, 124) <= all_low
    assert flux.rectangle(0, 1, 84, 107) <= excluded(UPPER) | all_low
    # For 128g <= 1 and 128q >= 107, 2gq(1-q)w² < 1/512.
    assert 2 * Q(1, 128) * Q(107 * 21, 128**2) * Q(15, 16) ** 2 < Q(1, 512)
    assert Q(3, 64) * Q(10, 118) == Q(15, 3776) > (Q(63, 2048) + Q(1, 31)) ** 2
    g = Q(1, 128)
    q0 = 2 * (1 - g) * (1 - g / Q(11, 16)) / (3 - 2 * g)
    assert q0 == Q(11049, 16808) > Q(84, 128)
    assert (
        (Q(1, 512) / (2 * g)) * Q(44, 84) == Q(11, 168) > (Q(127, 8192) + Q(6, 25)) ** 2
    )
    print("PASS bounds on q, inward sign and initial warp derivative")


def cells(interval):
    records = [r for r in inputs() if r[-2] == interval]
    seen = {(i, j) for _, _, i, j, *_ in records}
    leaves = sum(int(d[4]) + int(d[5]) for *_, d in records)
    hits = sum(int(d[-3]) for *_, d in records)
    states = sum(r[0] for r in records)
    depth = max((int(d[-2]) for *_, d in records), default=0)
    print(
        f"PASS high q on [{Q(interval[0])},{Q(interval[1])}], {len(seen)} squares, {len(records)} panels, {leaves} leaves, {hits} strict tests, {states} states, depth {depth}",
        flush=True,
    )
    return seen


def records():
    checks()
    strict_exclusions(inputs())
    return cells(flux.BOTTOM)


def upper():
    return cells(UPPER)


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="lowhigh-") as temp:
        for mode in {m for _, m, *_ in rows}:
            subprocess.run(
                [
                    "clang++",
                    *middle.FLAGS,
                    *flux.FLAGS["edge"],
                    "-x",
                    "c++",
                    "-",
                    "-o",
                    Path(temp) / mode,
                ],
                input=source(mode),
                text=True,
                cwd=HERE,
                check=True,
            )

        def run(row):
            _, mode, i, j, g, q, h, w, qw, interval, data = row
            got = subprocess.check_output(
                [
                    Path(temp) / mode,
                    "1",
                    *data[:4],
                    *interval,
                    str(128 * g),
                    str(128 * q),
                    h,
                    w,
                    qw,
                ],
                text=True,
            )
            if got.split() != ["PASS", *data]:
                raise RuntimeError(f"Different output at {i,j}: {got}")

        with ThreadPoolExecutor(jobs) as pool:
            tasks = [pool.submit(run, row) for row in sorted(rows, reverse=True)]
            for i, t in enumerate(as_completed(tasks), 1):
                t.result()
                if i == len(tasks) or i % 10 == 0:
                    print(f"Replayed high q {i}/{len(tasks)}", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=8, choices=range(1, 33))
    p.add_argument("--records-only", action="store_true")
    opts = p.parse_args()
    flux.constants()
    for r in ("outer", "sides", "strip"):
        flux.records(r)
    assert not records() & upper()
    if not opts.records_only:
        replay(inputs(), opts.jobs)
