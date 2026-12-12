"""Necessary incidence conditions on full refined profiles. No SAT result is used as proof."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "round49"))
from chain import Chain


class TwoCopies(Chain):
    def __init__(self, a, b, *, obstruction=True, **options):
        super().__init__(a, b, obstruction=obstruction, **options)
        self.twice = []
        m, n = sorted((len(a), len(b)))
        if not obstruction or m > 5:
            return
        first = int(len(b) < len(a))
        side = [
            self.duplicates[: len(self.roots[0])],
            self.duplicates[len(self.roots[0]) :],
        ]
        self.many = self.counts_to(self.duplicates, 3)[2]
        self.high = self.gate("high_any", sum(self.heavy, []), False)
        guard = [self.many, self.high]
        if m <= 4 or m == n == 5:
            self.add("two_copies", guard)
        elif n <= 8:
            # Each repeat must be on the longer side and have two distinct neighbours.
            for repeated in side[first]:
                self.add("two_copies", guard + [-repeated])
            for row, repeated in zip(self.sides[1 - first][2], side[1 - first]):
                hits = [
                    self.gate("contact", [root, -cell])
                    for root, cell in zip(self.roots[first], row)
                ]
                two = self.counts_to(hits, 2)[1]
                self.twice.append(two)
                self.add("two_copies", guard + [-repeated, two])
        else:
            # The two repeats cannot both belong to the shorter side.
            self.add("two_copies", guard + [-self.counts_to(side[first], 2)[1]])

            # For a split pair, count true ternary inputs containing the short-side repeat.
            other = self.gate("other_repeat", side[1 - first], False)
            triples = [i for g in self.sides[first][0] if len(g) == 3 for i in g]
            maps = self.maps[first]
            for i in range(len(maps)):
                occurrences = [maps[j][i] for j in triples if i in maps[j]]
                if len(occurrences) >= 2:
                    self.add(
                        "split_ternary",
                        guard + [-other, -self.counts_to(occurrences, 2)[1]],
                    )
