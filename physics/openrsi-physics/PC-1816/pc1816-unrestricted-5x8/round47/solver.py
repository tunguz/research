"""New necessary conditions for the reduced 3–5 slot solver from Round 46."""

from itertools import permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "round46"))
from exceptional import Exceptional


class Structural(Exceptional):
    """Use only for full profiles seeking a perfect quantum advantage.

    Inherited presets and word-separation methods match the Round 46 model.
    Set obstruction=False to test a realization without requiring an advantage.
    """

    def __init__(self, a, b, *, obstruction=True, useful=False, **options):
        super().__init__(a, b, obstruction=obstruction, useful=useful, **options)
        self.duplicates = []
        self.large_blocks = []
        if not obstruction:
            return
        m, n = sorted((len(a), len(b)))
        for maps in self.maps:
            for i in range(len(maps)):
                # Count the direction only once no matter how many later
                # occurrences have the same representative.
                self.duplicates.append(
                    self.gate(
                        "occurs_again",
                        (row[i] for row in maps[i + 1 :] if i in row),
                        False,
                    )
                )
        high = self.counts_to(sum(self.heavy, []), 2)
        copies = self.counts_to(self.duplicates, 2)
        if m <= 5:
            self.add("one_high", [copies[0], high[1]])
        if m <= 4 or (m == 5 and n <= 8):
            self.add("one_repeat", [copies[1], high[0]])
        if m * n < 45:
            # Every full measurement contains at least one spanning triple.
            for x in self.A:
                for y in self.B:
                    self.large_blocks.append(
                        self.counts_to([-self.E[i][j] for i in x for j in y], 2)[1]
                    )
            self.atleast(self.large_blocks, 2)
            if any(t > 3 for t in list(a) + list(b)):
                self.triples([x[:3] for x in self.A], [y[:3] for y in self.B])

    def triples(self, A, B):
        """Additional clauses for a particular selection, which need not span."""
        if len(A) * len(B) >= 45 or len(A) != len(self.A) or len(B) != len(self.B):
            raise ValueError("not a sub-45 selection")
        for g, chosen in list(zip(self.A, A)) + list(zip(self.B, B)):
            if len(chosen) != 3 or len(set(chosen)) != 3 or not set(chosen) <= set(g):
                raise ValueError("choose three slots in each input")
        dense, matched = [], []
        for x in A:
            for y in B:
                dense.append(
                    self.counts_to([-self.E[i][j] for i in x for j in y], 2)[1]
                )
                matched.append(
                    self.gate(
                        "matching",
                        [
                            self.gate("diagonal", [self.E[i][j] for i, j in zip(x, p)])
                            for p in permutations(y)
                        ],
                        False,
                    )
                )
        self.add("singletons", dense)
        # If the only dense block admits a positive matching, the
        # selected triples would already admit a classical response.
        for i, witness in enumerate(matched):
            self.add("one_block", [-witness] + dense[:i] + dense[i + 1 :])
