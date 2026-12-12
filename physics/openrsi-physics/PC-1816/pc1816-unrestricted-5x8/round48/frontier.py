"""Necessary conditions on full 3–5 slot profiles seeking a perfect advantage."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "round47"))
from solver import Structural


class Frontier(Structural):
    """Structural plus a count of distinct exceptional directions.

    Setting maximal=True assumes maximally entangled rank-one ternary
    measurements for the extra bound. It does not solve realizability.
    """

    def __init__(self, a, b, *, obstruction=True, maximal=False, **options):
        if maximal and set(a) | set(b) != {3}:
            raise ValueError("the maximal-entanglement bound requires ternary inputs")
        super().__init__(a, b, obstruction=obstruction, **options)
        self.exceptional = []
        if not obstruction:
            return
        high = sum(self.heavy, [])
        for repeat, large in zip(self.duplicates, high):
            self.exceptional.append(self.gate("exceptional", [repeat, large], False))
        m, n = sorted((len(a), len(b)))
        if m <= 4 or (m == 5 and n <= 8):
            self.add("two_directions", [self.counts_to(self.exceptional, 2)[1]])
        if maximal and m * n < 45:
            self.add("maximal_sum", [self.counts_to(self.duplicates + high, 3)[2]])

