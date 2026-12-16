"""Finite-time test for two slopes at fixed g and curvature. See halfline_order.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from halfline_vertex import raw_solver, sub, compile_cpp
import vertex_flow


def source():
    base = vertex_flow.source(False)
    s = base[: base.index("using V =")] + raw_solver()
    s = sub(
        s,
        "  u.slope=0.; u.dlambda=1.; u.drad=2*(1-major);",
        "  u.slope=u.dlambda=u.drad=0.;",
    )
    s = sub(
        s,
        "  R.grow(mG, gt);",
        """  double lost=gt, lostQ=qt;
  for (int j=1;j<=N+2;j++) lost+=g[j].z;
  for (int j=1;j<=N+3;j++) lostQ+=q[j].z;
  if(wide(lost)>=major.lo() || wide(lostQ)>=1.) throw Bad{};
  R.grow(mG, gt);""",
    )
    return s + Path(__file__).with_suffix(".cpp").read_text()


def grid():
    # All inputs are fractions with small integer numerators and denominators.
    gs = [Q(i, 32) for i in range(1, 32)]
    offsets = [Q(i, 16) for i in range(-32, 43)]
    levels = [Q(i, 192) for i in range(65, 96)]
    levels.extend(Q(1, 2) - Q(1, 2**i) for i in (8, 10, 12, 14, 16, 20, 24, 28))
    levels.extend(Q(1, 3) + Q(1, 2**i) for i in (9, 11, 13))
    for g in gs:
        for b in offsets:
            if b != g:
                yield g, b, sorted(levels, reverse=True)


def labels(binary, batch):
    def frac(x):
        if max(abs(x.numerator), x.denominator) >= 2**50:
            raise ValueError("Input numerator or denominator too large")
        return f"{x.numerator} {x.denominator}"

    data = "".join(f"{frac(g)} {frac(b)} {frac(m)}\n" for g, b, ms in batch for m in ms)
    out = run([binary], input=data, text=True, capture_output=True, check=True)
    results = out.stdout.splitlines()
    if len(results) != sum(len(ms) for _, _, ms in batch):
        raise RuntimeError("Wrong number of comparison results")
    if not set(results) <= {"above", "below", "outside", "unknown"}:
        raise RuntimeError("Unrecognized comparison label")
    return results


def process(binary, batch):
    rows = iter(labels(binary, batch))
    counts = Counter()
    reversals = []
    for g, b, ms in batch:
        plus = None
        lower = False
        bracketed = False
        counts["lines"] += 1
        if any(a <= b0 for a, b0 in zip(ms, ms[1:])):
            raise ValueError("m values must decrease strictly")
        for m in ms:
            tag = next(rows)
            counts[tag] += 1
            if tag == "above":
                if plus is None:
                    plus = m
                if lower:
                    bracketed = True
            if tag == "below":
                if plus is not None:
                    reversals.append(tuple(map(str, (g, b, plus, m))))
                lower = True
        if bracketed:
            counts["bracketed"] += 1
    return counts, reversals


def corollary():
    """Check the two rectangles used in §5 against the saved grid."""
    from halfline_interval import tiles

    entries = set(tiles())
    for n in range(88, 128):
        j0 = 26 if n < 96 else 14
        assert all((n, j) in entries for j in range(j0, 32))
        m = Q(n + 1, 256)
        assert 2 * m**3 * (1 - m) * Q(j0, 32) <= Q(7, 128)
    m = Q(11, 32)
    assert 2 * m**3 * (1 - m) < Q(7, 128)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--source", action="store_true")
    p.add_argument("--line", nargs="+", type=Q, metavar="G_B_M")
    opt = p.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if opt.jobs < 1:
        p.error("jobs must be positive")
    if opt.source:
        print(source())
        return
    if opt.line:
        if len(opt.line) < 3:
            p.error("Specify g b m and optionally more m values")
        g, b, *ms = opt.line
        if not 0 < g < 1 or g == b or any(not Q(1, 3) < m < Q(1, 2) for m in ms):
            p.error("Need 0<g<1, g!=b and 1/3<m<1/2")
        work = [(g, b, sorted(set(ms), reverse=True))]
    else:
        corollary()
        work = list(grid())
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "compare"
        path = exe.with_suffix(".cpp")
        path.write_text(source())
        compile_cpp(path, exe)
        if opt.line:
            for m, tag in zip(work[0][2], labels(exe, work)):
                print("m", m, tag)
        with ThreadPoolExecutor(opt.jobs) as pool:
            totals = Counter()
            found = []
            for c, r in pool.map(
                lambda batch: process(exe, batch),
                (work[i : i + 24] for i in range(0, len(work), 24)),
            ):
                totals.update(c)
                found.extend(r)
        print(dict(totals))
        print("certified reversals", len(found))
        for line in found:
            print("g, b, m1, m2", *line)


if __name__ == "__main__":
    main()
