"""Optional SAT integration regressions. No theorem depends on SAT."""
import unittest
from frontier import Frontier
from controls import fixtures
from reference import ref, representatives


class Checks(unittest.TestCase):
    def make(self, a, b, **kw):
        model = Frontier(a, b, **kw)
        self.addCleanup(model.cnf.delete)
        return model

    def test_merged_count(self):
        for m, n in [(4, 12), (5, 8), (8, 5)]:
            s = self.make([3] * (m - 1) + [4], [3] * n)
            self.assertEqual(len(s.exceptional), 3 * (m + n) + 1)
            self.assertEqual(s.counts["two_directions"], 1)
            self.assertFalse(s.counts["maximal_sum"])
            s.amo(s.exceptional)
            self.assertIs(s.solve(5.0), False)

    def test_scope(self):
        for m, n in [(5, 9), (6, 7)]:
            s = self.make([3] * m, [3] * n)
            self.assertFalse(s.counts["two_directions"])
            self.assertFalse(s.counts["maximal_sum"])
        with self.assertRaises(ValueError):
            self.make([3] * 5, [4] * 8, maximal=True)
        s = self.make([3] * 6, [3] * 7, maximal=True)
        self.assertEqual(s.counts["maximal_sum"], 1)
        s.add("test", [-s.counts_to(s.duplicates + sum(s.heavy, []), 3)[2]])
        self.assertIs(s.solve(5.0), False)

    def test_reference(self):
        for name, m in fixtures():
            s = self.make(m["alice"], m["bob"], obstruction=name == "cabello",
                          maximal=name == "cabello")
            for row, vals in zip(s.E, m["rows"]):
                for e, bit in zip(row, vals):
                    s.add("pin", [e if bit == "1" else -e])
            self.assertFalse(s.counts["maximal_sum"])
            if name == "cabello":
                for maps, side in zip(s.maps, ref.cabello()):
                    for domain, root in zip(maps, representatives(side)[1]):
                        s.add("pin_direction", [domain[root]])
                s.all_words()
            else:
                self.assertFalse(s.exceptional)
            self.assertIs(s.solve(10.0), True)
            self.assertEqual(s.decode(), m)
            if name == "cabello":
                self.assertEqual(sum(v in s.pos for v in s.duplicates), 3)
                self.assertEqual(sum(v in s.pos for v in sum(s.heavy, [])), 33)
                self.assertEqual(sum(v in s.pos for v in s.exceptional), 36)


if __name__ == "__main__":
    unittest.main()

