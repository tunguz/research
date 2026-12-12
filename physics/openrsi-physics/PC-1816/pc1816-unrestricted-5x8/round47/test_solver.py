"""Optional python-sat regressions. The stand-alone proofs use no SAT solver."""

import unittest
from solver import Structural
from controls import fixtures


class Regression(unittest.TestCase):
    def make(self, a, b, **opts):
        model = Structural(a, b, **opts)
        self.addCleanup(model.cnf.delete)
        return model

    def test_physical(self):
        for name, m in fixtures():
            with self.subTest(name=name):
                s = self.make(m["alice"], m["bob"], obstruction=name == "cabello")
                for row, values in zip(s.E, m["rows"]):
                    for e, x in zip(row, values):
                        s.add("pin", [e if x == "1" else -e])
                if name == "cabello":
                    s.all_words()
                    self.assertFalse(s.large_blocks)
                self.assertIs(s.solve(10.0), True)
                self.assertEqual(s.decode(), m)

    def test_minima(self):
        for m, n in [(4, 11), (5, 8), (8, 5)]:
            for condition in ("directions", "blocks"):
                s = self.make([3] * m, [3] * n)
                arr = s.duplicates + sum(s.heavy, []) if condition == "directions" else s.large_blocks
                self.assertTrue(arr)
                s.amo(arr)
                self.assertIs(s.solve(5.0), False)

    def test_unguarded_regions(self):
        s = self.make([3] * 6, [3] * 7)
        self.assertFalse(s.counts["one_high"])
        self.assertFalse(s.counts["one_repeat"])
        self.assertEqual(len(s.large_blocks), 42)
        s = self.make([3] * 5, [3] * 9)
        self.assertTrue(s.counts["one_high"])
        self.assertFalse(s.counts["one_repeat"])
        self.assertFalse(s.large_blocks)

    def test_automatic_selection(self):
        s = self.make([3, 4, 5, 3, 3], [3] * 8)
        self.assertEqual(s.counts["one_block"], 40)
        with self.assertRaises(ValueError):
            s.triples(s.A, s.B)


if __name__ == "__main__":
    unittest.main()
