"""Audit the all-order angular comparison in CC_MINIMUM.md."""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re

from cc_order_five import comparison, identities, maximum_principle, shear_and_phase
from cc_middle_bounds import cuts, energy_blocks

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def check_parameters():
    shear_and_phase()
    for pair, d, factor in ((4, 128, F(1, 2)), (5, 512, F(2))):
        assert factor * F(64, d) == F(1, 4)
        assert factor * F(224, d) == F(7, 8)
        assert F(1, 2 * d) <= F(1, 256)
        assert F(64, d) > F.from_float(.12)
    assert F(1, 4) < F(7, 8) < 1


def audit(root):
    note = (root / "CC_MINIMUM.md").read_text()
    sources = re.findall(r"^([0-9a-f]{64})  (\w+\.cpp)$", note, re.M)
    assert len(sources) == 3
    for digest, name in sources:
        assert sha256((root / name).read_bytes()).hexdigest() == digest, name
    entries = {}
    for row in (root / "cc_minimum_replay.txt").read_text().splitlines():
        result, *rest = row.split()
        assert result == "PASS", row
        pair, i, calls, propagated, transfers, steps = map(int, rest)
        assert (pair, i) not in entries
        assert calls >= propagated > 0 and steps >= transfers >= 0
        entries[pair, i] = (calls, propagated, transfers, steps)
    assert entries.keys() == {(p, i) for p in (4, 5) for i in range(64, 224)}
    for pair in (4, 5):
        totals = tuple(map(sum, zip(*(entries[pair, i] for i in range(64, 224)))))
        expected = {
            4: (600158, 299279, 453886, 102254519),
            5: (947648, 472544, 938782, 152296260),
        }
        assert totals == expected[pair]
        print(f"PASS pair {pair}, 160 sectors, boxes / propagated / transfers / steps", *totals)


if __name__ == "__main__":
    identities()
    maximum_principle()
    energy_blocks()
    cuts()
    comparison()
    check_parameters()
    print("PASS terminal primitive, energy bounds, shear coverage and jet ranges.")
    audit(Path(__file__).resolve().parent)
