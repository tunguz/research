"""Cross-check the last two columns directly from the saved mesh indices.

This does not use the solver drivers, their parsers or their interval union.
It tests coverage of closed rectangles, never just representative points.
"""

from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent
PITCH = 128  # subdivisions per unit of 128q
FLOOR = 2 * Q(100 * 28, 128**2) * Q(11, 16) ** 2
ENDS = (Q(0), FLOOR / 2**20, *(Q(1, 2**d) for d in range(22, 11, -1)))
LEVELS = tuple(zip(ENDS, ENDS[1:]))


def cover(rows):
    """Mark a tile only if one panel spans its entire K, q and feasible g."""
    mask = [0] * (2 * PITCH)
    for row in rows:
        j, m, n = map(int, row[:3])
        a, b, c, d = map(int, row[-13:-9])
        assert j in (98, 99) and j * n <= c < d <= (j + 1) * n
        assert a == 0 < b <= m and PITCH % n == 0
        lo, hi = (Q(float(x)) for x in row[6:8])
        # The global floor suffices on both columns, even at 128q = 100.
        hi = min(hi, FLOOR * Q(b, 128 * m))
        bits = sum(1 << i for i, (l, h) in enumerate(LEVELS) if lo <= l < h <= hi)
        for t in range((c - 98 * n) * PITCH // n, (d - 98 * n) * PITCH // n):
            mask[t] |= bits
    return mask


def check():
    assert len(LEVELS) == 12 and ENDS[1] == Q(21175, 2**37) and ENDS[-1] == Q(1, 4096)
    base = [s.split() for s in (HERE / "second43.txt").read_text().splitlines()]
    extra = [s.split() for s in (HERE / "negative43.txt").read_text().splitlines()]
    early = base + [r[1:] for r in extra if r[0] != "after"]
    late = [r[1:] for r in extra if r[0] == "after"]
    assert len(late) == 44 and sum(int(r[-1]) for r in late) == 5115819
    full = (1 << len(LEVELS)) - 1
    target = 1 << LEVELS.index((Q(1, 2**18), Q(1, 2**17)))
    # Negative control. Omitting the new test must expose exactly the
    # designated 44 tiles. This is a property of this particular table.
    assert cover(early) == [
        full ^ target if 112 <= i < 128 + 28 else full for i in range(2 * PITCH)
    ]
    assert cover(early + late) == [full] * (2 * PITCH)
    print("PASS independent coverage of 3072 closed tiles, 44 exposed by omission")


if __name__ == "__main__":
    check()
