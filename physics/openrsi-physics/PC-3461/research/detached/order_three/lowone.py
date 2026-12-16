"""Order three, 0 < K <= 1/256, row one of the central-flux cover."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

import flux
import rowtwo

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent
COLUMNS = set(range(28, 83))
# Panels, terminal boxes, strict tests, sampled states and maximum depth.
TOTALS = (55, 17700206, 4019374, 2367302246, 31)


def records():
    """Check exact tiling by complete column records on the lower band."""
    assert tuple(Q(float(x)) for x in flux.BOTTOM) == (0, Q(1, 256))
    panels = {}
    leaves = tests = states = depth = 0
    for line in (HERE / "lowone.txt").read_text().splitlines():
        parent, scale, step, weight, qweight, *data = line.split()
        j, m = int(parent), int(scale)
        assert j in COLUMNS and (1, j) not in panels and m in (2, 4, 8, 16)
        assert 0 < Q(float(step)) <= Q(0.315)
        assert 0 < int(weight) <= 8192 and 0 < Q(float(qweight)) <= 8
        assert 2 * 128 * Q(1, 256 * m) == Q(1, m) <= 1
        vals = list(map(int, data))
        a, b, c, d, roots, splits, bound, escape, node, cap, hit, level, work = vals
        assert min(vals) >= 0 and (a, b) == (m, 2 * m)
        assert (c, d) == (j * m, (j + 1) * m)
        assert roots == 56 * (b - a) * (d - c)
        assert roots + splits == bound + escape + node + cap + hit
        assert level <= 55 and work <= 200 * (roots + 2 * splits)
        # The raw grid endpoints remain binary64-exact even if all bisections
        # act in one coordinate. No reliance on the distribution of splits.
        assert max(256 * m, 49 * 64) * 2**level < 2**53
        panels[1, j] = [(Q(c, m), Q(d, m), step, weight, qweight, m, data)]
        leaves += roots + splits
        tests += hit
        states += work
        depth = max(depth, level)
    assert set(panels) == {(1, j) for j in COLUMNS}
    count = len(panels)
    assert (count, leaves, tests, states, depth) == TOTALS
    positive_bound(panels)
    print(
        f"PASS lowone, {len(panels)} squares, {count} panels, "
        f"{leaves} leaves, {tests} strict tests, {states} states, depth {depth}",
        flush=True,
    )
    return panels


def positive_bound(panels):
    """Positive inward sign forces 128g < 1 through K = 1/607."""
    # An empty square may be used in this bound only with zero HIT boxes.
    excluded = {
        (int(data[0]), int(data[2]))
        for region in ("tiny", "bottom")
        for _, _, data in flux.records(region)
        if int(data[-3]) == 0
    }
    excluded.update(
        key for key, rows in panels.items() if all(int(p[-1][-3]) == 0 for p in rows)
    )
    assert flux.rectangle(3, 4, 26, 30) <= excluded
    assert flux.rectangle(1, 3, 26, 43) <= excluded

    def low(q):
        return 2 * q * (1 - q) * Q(11, 16) ** 2

    # The lower bound for K/g over [q_min, 2/3] occurs at q_min.
    for i, j in ((4, 26), (3, 30)):
        assert Q(1, 256) / Q(i, 128) < low(Q(j, 128)) < low(Q(2, 3))
    g = Q(1, 128)
    q0 = 2 * (1 - g) * (1 - g / Q(15, 16)) / (3 - 2 * g)
    assert 128 * q0 == Q(241808, 2865) < 85
    ratio = 2 * Q(43, 128) * Q(85, 128) * Q(11, 16) ** 2
    assert ratio == Q(442255, 2097152)
    assert ratio / 128 == Q(442255, 268435456) > Q(1, 607)
    assert Q(128, 256) / ratio == Q(1048576, 442255) < Q(19, 8)
    print("PASS positive inward sign implies 128g<1 through K=442255/268435456")


def replay(rows, jobs):
    # The same compiled solver accepts any refined input indices.
    rowtwo.replay(rows, jobs, interval=flux.BOTTOM)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--records-only", action="store_true")
    p.add_argument("--jobs", type=int, choices=range(1, 33), default=8)
    args = p.parse_args()
    flux.constants()
    for name in ("outer", "sides", "strip"):
        flux.records(name)
    rows = records()
    if not args.records_only:
        replay(rows, args.jobs)
