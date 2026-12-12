"""SAT filters for the Round 49 counts and a whole-input chain witness."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "round48"))
from frontier import Frontier


def require_witness(s, groups, keep, edges):
    """Encode the Round 46 path and cycle weights on the induced graph.

    Groups partition range(len(keep)). Each edge has form (i,j,literal)
    with the literal true for a forbidden pair. The retained graph must
    have maximum degree two. A retained group may be empty.
    """
    n = len(keep)
    pick = [s.new() for _ in groups]
    tag = "chain"
    s.add(tag, pick)
    active = [None] * n
    for g, b in zip(groups, pick):
        for v in g:
            active[v] = s.gate(tag, [b, keep[v]])
    # A directed path starts at its source. A directed cycle has one
    # chosen start. Its index is propagated to the entire component.
    ids = [[s.new() for _ in range((n - 1).bit_length())] for _ in keep]
    pos = [[s.new() for _ in keep] for _ in keep]
    src = [[] for _ in keep]
    dst = [[] for _ in keep]
    last = [[] for _ in keep]
    for i, j, edge in edges:
        a, b = s.new(), s.new()
        s.add(tag, [-active[i], -active[j], -edge, a, b])
        s.add(tag, [-a, -b])
        for u, v, arc in [(i, j, a), (j, i, b)]:
            for lit in (active[u], active[v], edge):
                s.add(tag, [-arc, lit])
            src[v].append(arc)
            dst[u].append(arc)
            last[u].append(s.gate(tag, [arc, pos[v][0]]))
            for x, y in zip(ids[u], ids[v]):
                s.add(tag, [-arc, -x, y])
                s.add(tag, [-arc, x, -y])
            for k in range(n):
                s.add(tag, [-arc, pos[v][0], -pos[u][k]] + pos[v][k + 1 : k + 2])
    units = []
    for v in range(n):
        s.amo(src[v])
        s.amo(dst[v])
        s.amo(pos[v])
        s.add(tag, [-active[v]] + pos[v])
        for lit in pos[v]:
            s.add(tag, [-lit, active[v]])
        start = pos[v][0]
        s.add(tag, [-active[v], start] + src[v])
        for k, lit in enumerate(ids[v]):
            s.add(tag, [-start, lit if (v >> k) & 1 else -lit])
        # Count positions 0,3,6,... . An end at such a position
        # rules out a path, and contributes zero on a cycle.
        mult = s.gate(tag, pos[v][::3], False)
        s.add(tag, [-mult] + dst[v])
        units.append(s.gate(tag, [mult] + [-x for x in last[v]]))
    # Weight equals number of picked groups minus one. Saturating
    # thresholds at len(pick) suffices to reject any overflow.
    cap = len(pick)
    picked = s.counts_to(pick, cap)
    weight = s.counts_to(units, cap)
    for x, y in zip(picked[1:], weight):
        s.add(tag, [-x, y])
        s.add(tag, [x, -y])
    s.add(tag, [-weight[-1]])
    return pick


class Chain(Frontier):
    """Necessary tests on complete profiles. Do not use on selected sublists."""

    def __init__(self, a, b, *, obstruction=True, witness=True, **options):
        super().__init__(a, b, obstruction=obstruction, **options)
        self.witness = []
        if not obstruction:
            return
        m, n = sorted((len(a), len(b)))
        if m <= 5:
            ha, hb = self.heavy if len(a) <= len(b) else self.heavy[::-1]
            self.repeats = self.gate("repeat", self.duplicates, False)
            self.three = self.counts_to(ha + hb, 3)[2]
            # Beyond eight opposite inputs only the placement of both
            # high directions on the five-input side remains possible.
            self.add(
                "two_high",
                [self.repeats, self.three]
                + ([self.counts_to(ha, 2)[1]] if m == 5 and n > 8 else []),
            )
        if witness:
            na = len(self.E)
            groups = list(self.A) + [[na + j for j in g] for g in self.B]
            edges = (
                (i, na + j, -x)
                for i, row in enumerate(self.E)
                for j, x in enumerate(row)
            )
            self.witness = require_witness(self, groups, sum(self.keep, []), edges)
