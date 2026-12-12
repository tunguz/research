"""All original chain controls plus regression checks for the placements and degree clauses."""

import unittest
from pathlib import Path
import importlib.util
from twocopies import TwoCopies

PRE = Path(__file__).resolve().parents[1] / "round49"
spec = importlib.util.spec_from_file_location("chain_checks", PRE / "test_solver.py")
prior = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)


class Tests(prior.Tests):
    def make(self, a, b, **kw):
        s = TwoCopies(a, b, **kw)
        self.addCleanup(s.cnf.delete)
        return s

    def test_placement(self):
        for a, b in [(4, 11), (11, 4), (5, 5), (5, 8), (8, 5), (5, 9), (9, 5)]:
            s = self.make([3] * a, [3] * b, witness=False)
            lo, hi = s.duplicates[: 3 * a], s.duplicates[3 * a :]
            if a > b:
                lo, hi = hi, lo
            guard = [-s.high, -s.many]
            if min(a, b) == 4 or a == b == 5:
                self.assertFalse(s.cnf.solve(assumptions=guard))
            elif max(a, b) <= 8:
                self.assertEqual(len(s.twice), len(hi))
                self.assertFalse(s.cnf.solve(assumptions=guard + [lo[0]]))
                self.assertFalse(s.cnf.solve(assumptions=guard + [hi[0], -s.twice[0]]))
            else:
                self.assertFalse(s.cnf.solve(assumptions=guard + [lo[0], lo[1]]))
                maps = s.maps[int(a > b)]
                self.assertGreater(s.counts["split_ternary"], 0)
                self.assertFalse(
                    s.cnf.solve(assumptions=guard + [hi[0], maps[0][0], maps[3][0]])
                )
        for a, b, obs in [(6, 7, True), (5, 8, False)]:
            s = self.make([3] * a, [3] * b, obstruction=obs)
            self.assertEqual(s.counts["two_copies"], 0)


if __name__ == "__main__":
    unittest.main()
