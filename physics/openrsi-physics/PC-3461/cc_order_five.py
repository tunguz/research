"""Exact inequalities, source hashes and replay audit for CC_ORDER_FIVE.md."""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re

from cc_middle_bounds import maximum_principle
from cc_order_four import audit_inputs, comparison, identities, phase_steps

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def shear_and_phase():
    # For each theta the sheared strip includes [5/32,35/32] in r.
    displacement = 8 * F(1, 256)
    assert F(1, 8) + displacement == F(5, 32) < F.from_float(.16)
    assert F(9, 8) - displacement == F(35, 32) > F.from_float(1.075)
    assert F(1, 8) - displacement > 0
    assert F(9, 8) + displacement < 2
    assert F(7550, 400) > 6 * F(22, 7)
    assert F(6390 - 88, 400) > 5 * F(22, 7)


def audit(root):
    audit_inputs(root)
    note = (root / "CC_ORDER_FIVE.md").read_text()
    sources = re.findall(r"^([0-9a-f]{64})  (\w+\.cpp)$", note, re.M)
    assert len(sources) == 3
    for digest, name in sources:
        assert sha256((root / name).read_bytes()).hexdigest() == digest, name
    entries = {}
    for row in (root / "cc_order_five_replay.txt").read_text().splitlines():
        result, *rest = row.split()
        assert result == "PASS", row
        pair, i, calls, propagated, stops, steps = map(int, rest)
        assert (pair, i) not in entries
        assert calls >= propagated > 0 and steps >= stops >= 0
        entries[pair, i] = (calls, propagated, stops, steps)
    assert entries.keys() == {(p, i) for p in (4, 5) for i in range(64, 256)}
    for pair in (4, 5):
        totals = tuple(map(sum, zip(*(entries[pair, i] for i in range(64, 256)))))
        expected = {
            4: (742036, 370058, 20, 133981363),
            5: (857312, 427113, 18, 127027834),
        }
        assert totals == expected[pair]
        print(f"PASS pair {pair}, 192 sectors, boxes / propagated / Sturm / steps", *totals)


if __name__ == "__main__":
    identities()
    comparison()
    phase_steps()
    maximum_principle()
    shear_and_phase()
    print("PASS terminal primitive, maximum principle, sheared coverage and phase bounds.")
    audit(Path(__file__).resolve().parent)
