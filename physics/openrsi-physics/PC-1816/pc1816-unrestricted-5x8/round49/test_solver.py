"""Optional SAT regressions. No exclusion relies on SAT."""

from collections import Counter
from itertools import product
import unittest

from pysat.solvers import Solver
from chain import Chain, require_witness
from controls import fixtures
from reference import ref, representatives


def possible(groups, keep, edges):
    """Direct evaluation of the path and cycle weights, independent of CNF."""
    for flags in product((False, True), repeat=len(groups)):
        vertices = {i for g, b in zip(groups, flags) if b for i in g if keep[i]}
        weight = 0
        while vertices:
            component = {vertices.pop()}
            todo = list(component)
            while todo:
                i = todo.pop()
                for u, v in edges:
                    if i == u or i == v:
                        x = u + v - i
                        if x in vertices:
                            vertices.remove(x)
                            component.add(x)
                            todo.append(x)
            size = len(component)
            if size % 3 == 1:
                if sum(u in component and v in component for u, v in edges) != size:
                    break
            weight += (size + 1) // 3
        else:
            if weight + 1 == sum(flags):
                return True
    return False


class Tests(unittest.TestCase):
    def make(self, a, b, **kw):
        s = Chain(a, b, **kw)
        self.addCleanup(s.cnf.delete)
        return s

    def bare(self):
        s = Chain.__new__(Chain)
        s.n = 0
        s.counts = Counter()
        s.cnf = Solver()
        self.addCleanup(s.cnf.delete)
        return s

    def test_small(self):
        groups = [[0, 1], [2], [3], [4, 5]]
        edges = list(product(range(3), range(3, 6)))
        s = self.bare()
        keep = [s.new() for _ in range(6)]
        edge = [s.new() for _ in edges]
        require_witness(s, groups, keep, [(u, v, x) for (u, v), x in zip(edges, edge)])
        for bits in product((False, True), repeat=9):
            selected = [uv for uv, yes in zip(edges, bits) if yes]
            if any(sum(i in uv for uv in selected) > 2 for i in range(6)):
                continue
            for live in product((False, True), repeat=6):
                pins = [x if b else -x for x, b in zip(edge + keep, bits + live)]
                self.assertEqual(
                    s.cnf.solve(assumptions=pins),
                    possible(groups, live, selected),
                    (bits, live),
                )

    def test_cycle_lengths(self):
        # Both examples have 15 vertices on either side lying on cycles.
        for size in (6, 10):
            s = self.bare()
            groups = [list(range(i, i + 6, 2)) for k in (0, 1) for i in range(k, 30, 6)]
            literal = s.new()
            s.add("unit", [literal])
            edges = [
                (b + i, b + (i + 1) % size, literal)
                for b in range(0, 30, size)
                for i in range(size)
            ]
            chosen = require_witness(s, groups, [literal] * 30, edges)
            self.assertIs(s.cnf.solve(assumptions=chosen), size == 10)

    def test_new_clauses(self):
        for m, n in [(4, 11), (5, 8), (8, 5)]:
            s = self.make([3] * (m - 1) + [4], [3] * n)
            self.assertEqual(s.counts["two_high"], 1)
            self.assertEqual(len(s.witness), m + n)
            s.add("pin", [-s.repeats])
            s.add("pin", [-s.three])
            self.assertIs(s.solve(5.0), False)
        for m, n in [(5, 9), (12, 5)]:
            s = self.make([3] * m, [3] * n)
            s.add("pin", [-s.repeats])
            s.add("pin", [-s.three])
            s.add("pin", [-s.counts_to(s.heavy[int(m > n)], 2)[1]])
            self.assertIs(s.solve(5.0), False)
        s = self.make([3] * 6, [3] * 7)
        self.assertEqual(s.counts["two_high"], 0)
        self.assertEqual(len(s.witness), 13)

    def test_control(self):
        for name, m in fixtures():
            s = self.make(m["alice"], m["bob"], obstruction=name == "cabello")
            for row, vals in zip(s.E, m["rows"]):
                for e, bit in zip(row, vals):
                    s.add("pin", [e if bit == "1" else -e])
            if name == "cabello":
                for maps, side in zip(s.maps, ref.cabello()):
                    for domain, root in zip(maps, representatives(side)[1]):
                        s.add("pin_direction", [domain[root]])
                s.all_words()
            else:
                self.assertFalse(s.witness)
            self.assertIs(s.solve(10.0), True)
            self.assertEqual(s.decode(), m)
            if name == "cabello":
                self.assertEqual(sum(v in s.pos for v in s.duplicates), 3)
                self.assertEqual(sum(v in s.pos for v in sum(s.heavy, [])), 33)
                self.assertEqual(sum(v in s.pos for v in s.witness), 1)


if __name__ == "__main__":
    unittest.main()
