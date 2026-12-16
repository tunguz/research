"""Join the row-wise order-three angular covers below 1/256."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

import band
import flux
import lowhigh
import lowone
import lowzero
import rowtwo

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent


def match_bounds(first):
    # No derivative-only leaf can exclude the presence of a positive match.
    no_hit = {
        key for key, rows in first.items() if all(int(p[-1][-3]) == 0 for p in rows)
    }
    assert flux.rectangle(0, 1, 28, 44) <= no_hit
    # Tiny covers j=26,27. lowone.positive_bound checks all rows i>=1.
    assert {
        (int(x[0]), int(x[2])) for _, _, x in flux.records("tiny") if int(x[-3]) == 0
    } >= flux.rectangle(0, 1, 26, 28)
    assert Q(1, 3) < Q(43, 128)
    assert 2 * Q(1, 3) * Q(2, 3) * Q(11, 16) ** 2 == Q(121, 576)
    # At the other inward sign q exceeds the axis curvature threshold.
    g = Q(32, 3 * 256)
    assert 2 * (1 - g) * (1 - g / Q(11, 16)) / (3 - 2 * g) > Q(43, 128)
    # At 1/512 and below, 128g<8/3. lowhigh.strict_exclusions handles
    # 128g<=2. Check the rest of this strip without any derivative leaves.
    second = rowtwo.records(bottom=True)
    ruled_out = {
        key for key, rows in second.items() if all(int(p[-1][-3]) == 0 for p in rows)
    }
    ruled_out.update(
        (int(x[0]), int(x[2])) for _, _, x in flux.records("tiny") if int(x[-3]) == 0
    )
    assert flux.rectangle(2, 3, 118, 124) <= ruled_out
    g = Q(32, 3 * 512)
    assert 128 * g == Q(8, 3)
    assert Q(3, 64) * Q(10, 118) == Q(15, 3776) > (2 * g * (1 - g) + Q(1, 45)) ** 2
    print("PASS 43<128q<118 and G_x(0)>1/45 on every match at 0<K<=1/512")


def remaining(left):
    recorded = set()
    for line in (HERE / "pre43.txt").read_text().splitlines():
        m, i, a, b = map(int, line.split())
        assert m == i == 0 and 45 <= a < b <= 117
        block = flux.rectangle(0, 1, a, b)
        assert not recorded & block
        recorded.update(block)
    assert left == recorded
    expected = flux.rectangle(0, 1, 45, 62) | flux.rectangle(0, 1, 75, 101)
    # On these two runs 45/128 < q < 101/128.
    assert all(
        2 * Q(j * (128 - j), 128**2) * Q(11, 16) ** 2 > Q(5, 32) for j in (45, 101)
    )
    assert Q(27, 128) * Q(11, 16) - Q(127, 8192) > Q(1, 8)
    assert left == expected
    pos = {(i, j) for i, j in left if j <= 85}
    neg = {(i, j) for i, j in left if j >= 84}
    assert pos | neg == left
    print(
        f"PASS 0<K<1/1024, {len(left)} left, at most {len(pos)} positive and {len(neg)} negative"
    )


def check(jobs=None):
    base, upper = band.check(jobs)
    assert lowzero.UPPER == lowhigh.UPPER
    z = lowzero.records()
    a = lowone.records()
    high = lowhigh.records()
    h_upper = lowhigh.upper()
    tail = lowhigh.inputs("lowtail.txt")
    assert all(row[-2] in (flux.BOTTOM, lowzero.INNER) for row in tail)
    more = {row[2:4] for row in tail if row[-2] == flux.BOTTOM}
    inner = {row[2:4] for row in tail if row[-2] == lowzero.INNER}
    assert more | inner == h_upper
    match_bounds(z[flux.BOTTOM])
    left = band.partition(base, [set(z[flux.BOTTOM]), set(a), high, more])
    # Audit both angular bands independently. Paired columns must
    # have a complete record on each side of their shared angular face.
    restricted = band.partition(
        left, [set(z[lowzero.INNER]), set(z[lowzero.UPPER]), h_upper - more]
    )
    assert len(upper) == 170 and not restricted
    middle = band.partition(
        left, [set(z[lowzero.INNER]), inner, set(z[lowzero.BRIDGE])]
    )
    assert not middle
    assert set(a) == flux.rectangle(1, 2, 28, 83)
    assert high >= flux.rectangle(1, 2, 83, 121)
    assert h_upper == flux.rectangle(0, 1, 83, 107)
    print("PASS all 185 squares (170 required) on [1/512,1/256], both inward signs")
    print("PASS all 185 squares on [1/1024,1/512], both inward signs")
    remaining(left)
    counts = band.totals(("lowzero", "lowone", "lowhigh", "lowtail"))
    assert counts == (371, 75059053, 20517850, 10199357404, 35)
    print(
        f"PASS lower refinement, {counts[0]} panels, {counts[1]} leaves, "
        f"{counts[2]} strict tests, {counts[3]} states, depth {counts[4]}",
        flush=True,
    )
    if jobs:
        lowzero.replay(z, jobs)
        lowone.replay(a, jobs)
        lowhigh.replay(lowhigh.inputs() + tail, jobs)
    return left


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument("--jobs", type=int, choices=range(1, 33), metavar="N")
    check(p.parse_args().jobs)
