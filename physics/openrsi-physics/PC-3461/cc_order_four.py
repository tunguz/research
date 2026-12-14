"""Exact checks and replay audit for CC_ORDER_FOUR.md."""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re

from cc_order_three_positive import comparison, identities, phase_box

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def phase_steps():
    phase_box()  # score 88
    a = H = F(1, 64)
    quarter = F(1, 4)
    w = F(22, 25)
    for R in [F(5, 8), F(13, 20)]:
        assert F(1, 128) + quarter * (1 + a) * H < a
        assert F(1, 128) + quarter * (a + R * H) < H

    # Score 75. R in [-5/8,0], p in [-1/10,3/8].
    R, p = F(5, 8), F(3, 8)
    z = (p**2 + p * H + H**2) / 3
    lower = quarter - R**2 - R * p - a / 4 - z / 2
    upper = quarter + R / 10 + a / 4
    assert -F(1, 2) + quarter * lower > -R
    assert -F(1, 8) + quarter * upper < 0
    assert quarter * (R * p + z) < F(1, 10)
    # At p=3/8, p' is strictly negative since R<=0 and Z>0.
    G6 = 3 - a - 4 * R * p - 2 * z
    om2 = 1 - a + (G6 / 2 - 1) / 4 - 3 * R**2 / 4
    assert min(w, om2 / w) > F(75, 100)

    # Score 45. |R| <= 13/20, with no initial condition on p.
    R = F(13, 20)
    assert F.from_float(0.3999) < F(2, 5)
    assert F(2, 5) + quarter * (F(1, 2) + R**2) < R
    assert quarter + quarter < R
    om2 = 1 - a - F(1, 4) - 3 * R**2 / 4
    assert min(w, om2 / w) > F(45, 100)
    assert F(6300, 400) > 5 * F(22, 7)


def audit_inputs(root):
    """Check the documented source versions and the middle-rectangle log."""
    for doc in ("CC_MIDDLE_BOUNDS.md", "CC_ORDER_FOUR.md"):
        note = (root / doc).read_text()
        sources = re.findall(r"^([0-9a-f]{64})  (\w+\.cpp)$", note, re.M)
        assert len(sources) == 3
        for digest, name in sources:
            assert sha256((root / name).read_bytes()).hexdigest() == digest, name
    middle = (root / "cc_middle_replay.txt").read_text().splitlines()
    assert len(middle) == 2
    for line, expected in zip(
        middle,
        (
            [4, 192, 41128, 20084, 17438, 23504788],
            [5, 192, 225258, 111381, 25764, 66185328],
        ),
    ):
        assert line.startswith("PASS all orders pair ")
        assert list(map(int, re.findall(r"\d+", line))) == expected
    print("PASS documented interval source hashes and middle-rectangle replay totals.")


def replay(path):
    entries = {}
    for row in path.read_text().splitlines():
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
            4: (1655282, 827161, 30, 312688417),
            5: (1105650, 551577, 21, 224757760),
        }
        assert totals == expected[pair], (pair, totals)
        print(
            f"PASS pair {pair}, 192 sectors, boxes / propagated / Sturm / steps",
            *totals,
        )


if __name__ == "__main__":
    identities()
    comparison()
    phase_steps()
    print("PASS oscillator, terminal integral and variable-rate Sturm checks.")
    audit_inputs(Path(__file__).resolve().parent)
    replay(Path(__file__).with_name("cc_order_four_replay.txt"))
