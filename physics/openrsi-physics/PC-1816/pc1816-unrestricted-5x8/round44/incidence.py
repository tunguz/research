"""Generate qutrit supports on a quotient incidence graph. Requires python-sat."""
from collections import Counter
from itertools import combinations, product, islice
from math import prod
from pathlib import Path
import sys

PREVIOUS = Path(__file__).resolve().parents[1] / "round43"
sys.path.insert(0, str(PREVIOUS))
import support as base


class Incidence(base.Master):
    """All distinct ray pairs determine at most one opposite ray in the quotient."""

    def __init__(self, mask, variable=False, gram=True, lex=True, useful=True,
                 fixed_counts=False):
        super().__init__(mask, variable)
        self.gram = gram
        self.sides = [(self.A, self.x, self.E), (self.B, self.y, base.transpose(self.E))]
        self.maps = [self.build_maps(*side) for side in self.sides]
        self.geometry()
        for groups, active, E in self.sides:
            opposite = self.B if groups is self.A else self.A
            other = self.y if groups is self.A else self.x
            if variable:
                if fixed_counts:
                    for v in active:
                        self.add("fixed", [v])
                self.plane_limit(groups, active, E, other, useful)
                if lex:
                    self.order(groups, active, E)
            if gram:
                self.overlaps(E, opposite)

    def amo(self, lits):
        """Sequential at-most-one encoding. Calls with small domains use pairs."""
        if len(lits) <= 5:
            for a, b in combinations(lits, 2):
                self.add("atmost", [-a, -b])
            return
        last = lits[0]
        for v in lits[1:-1]:
            t = self.new()
            self.add("atmost", [-v, -last])
            self.add("atmost", [-v, t])
            self.add("atmost", [-last, t])
            last = t
        self.add("atmost", [-lits[-1], -last])

    def build_maps(self, groups, active, E):
        choices = []
        for group in groups:
            distinct = self.variable or len(group) == 3
            for i in group:
                root = self.new()
                self.add("root", [-root, active[i]])
                domain = {i: root}
                for k in range(group.start if distinct else i):
                    a = self.new()
                    domain[k] = a
                    self.add("alias", [-a, active[i]])
                    self.add("alias", [-a, choices[k][k]])
                    for u, v in zip(E[i], E[k]):
                        self.add("copy", [-a, u, -v])
                        self.add("copy", [-a, v, -u])
                self.add("total", [-active[i]] + list(domain.values()))
                self.amo(list(domain.values()))
                choices.append(domain)
            if distinct:
                for k in range(group.start):
                    self.amo([choices[i][k] for i in group])
        return choices

    def geometry(self):
        a, b = self.maps
        # z is true exactly on perpendicular pairs of representatives.
        Z = []
        for i, row in enumerate(self.E):
            zr = []
            for j, v in enumerate(row):
                z = self.new()
                zr.append(z)
                self.add("point", [-z, a[i][i]])
                self.add("point", [-z, b[j][j]])
                self.add("point", [-z, -v])
                self.add("point", [z, -a[i][i], -b[j][j], v])
            Z.append(zr)
        if len(self.x) > len(self.y):
            Z = base.transpose(Z)
        # Sequential prefix flag: at most one representative annihilates both
        # endpoints of any fixed pair of distinct representative rays.
        for U, V in combinations(Z, 2):
            prev = None
            for j, (u, v) in enumerate(zip(U, V)):
                if prev:
                    self.add("line", [-prev, -u, -v])
                if j+1 < len(U):
                    t = self.new()
                    self.add("line", [-u, -v, t])
                    if prev:
                        self.add("line", [-prev, t])
                    prev = t

    def plane_limit(self, groups, active, E, other, useful):
        # Active zeros, unlike negated E bits, exclude the padded cells.
        for j, row in enumerate(base.transpose(E)):
            nz = []
            for i, v in enumerate(row):
                z = self.new()
                self.add("incident", [-z, active[i]])
                self.add("incident", [-z, other[j]])
                self.add("incident", [-z, -v])
                self.add("incident", [z, -active[i], -other[j], v])
                nz.append(z)
            if useful:
                self.add("useful", [-other[j]] + nz)
            for group in groups:
                for subset in combinations(group, 5):
                    self.add("plane", [-nz[i] for i in subset])

    def order(self, groups, active, E):
        # Compare adjacent active rows. A lexicographically least full table
        # among all within-setting row/column permutations satisfies both sides.
        for g in groups:
            for i in g[1:]:
                prefix = active[i]
                for a, b in zip(E[i-1], E[i]):
                    self.add("lex", [-prefix, -a, b])
                    t = self.new()
                    self.add("lex", [-prefix, a, b, t])
                    self.add("lex", [-prefix, -a, -b, t])
                    prefix = t

    def overlaps(self, E, groups):
        for U, V in combinations(E, 2):
            nonempty = self.new()
            for g in groups:
                both = []
                for j in g:
                    a, b, t = U[j], V[j], self.new()
                    both.append(t)
                    self.add("and", [-t, a])
                    self.add("and", [-t, b])
                    self.add("and", [-a, -b, t])
                self.add("gram", [-nonempty]+both)
                for t in both:
                    self.add("gram", [nonempty, -t]+[v for v in both if v != t])

    def sparse_zeros(self):
        """Branching preferences only. No assumptions or hard profile cap."""
        self.cnf.set_phases([-v for v in self.x+self.y]+[v for row in self.E for v in row])

    def representatives(self):
        # Compact indices in the decoded mask, not the original padded indices.
        out = []
        for groups, choices in zip((self.a, self.b), self.maps):
            idx = {i: k for k, i in enumerate(i for group in groups for i in group)}
            out.append([idx[next(k for k, z in choices[i].items() if z in self.pos)]
                        for i in idx])
        return out

    def conflicts(self, batch):
        changes = Counter()
        for flip in (False, True):
            R, E, A, B, x, y = ((base.transpose(self.R), base.transpose(self.E), self.b,
                                  self.a, self.y, self.x) if flip else
                                 (self.R, self.E, self.a, self.b, self.x, self.y))
            if not self.variable:
                A, B = ([g for g in T if len(g) == 3] for T in (A, B))
            if next(base.local_conflicts(R, E, A, B, x, y), None):
                raise RuntimeError("local geometry constraint failed")
            for clause in islice(base.gram_conflicts(R, E, self.A if flip else self.B), batch):
                if self.gram:
                    raise RuntimeError("encoded common-marginal constraint failed")
                changes["gram"] += 1
                self.add("late_gram", clause)
        if next(base.rank_conflicts(self.R, self.E), None):
            raise RuntimeError("a rank-four minor escaped the incidence encoding")
        flip = prod(map(len, self.a)) > prod(map(len, self.b))
        gen = (base.responses(base.transpose(self.R), self.b, self.a) if flip else
               base.responses(self.R, self.a, self.b))
        for w, _ in islice(gen, batch):
            self.word(w, flip)
            changes["word"] += 1
        return changes

    def all_words(self):
        flip = prod(map(len, self.A)) > prod(map(len, self.B))
        for w in product(*(self.B if flip else self.A)):
            self.word(w, flip)

