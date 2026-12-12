"""Optional solver tests, run with python3 -B test_coarse.py."""
import unittest

import z3
import coarse


class TestCoarse(unittest.TestCase):
    def test_inactive(self):
        mask = dict(alice=[1], bob=[2], rows=["10"])
        self.assertEqual(coarse.check(mask), "sat")
        self.assertEqual(coarse.check(mask, game=True), "unsat")
        # The only Alice effect is I. Force G = |0><0| via Bob's factor.
        s, _, _, _ = coarse.build(mask)
        s.add(z3.Real("b0_d0") == 1)
        self.assertEqual(s.check(), z3.sat)

    def test_normalization(self):
        self.assertEqual(coarse.check(dict(alice=[1], bob=[1], rows=["0"])), "unsat")
        mask = dict(alice=[1, 1], bob=[2], rows=["10", "01"])
        self.assertEqual(coarse.check(mask), "unsat")

    def test_game(self):
        mask = dict(alice=[1], bob=[2], rows=["??"])
        self.assertEqual(coarse.check(mask), "sat")
        self.assertEqual(coarse.check(mask, game=True), "unsat")
        s, p, A, B = coarse.build(mask)
        s.add(*list(coarse.game_clauses(p, A, B)))
        replay = z3.SolverFor("QF_NRA")
        replay.from_string(coarse.smt2(s, "QF_NRA"))
        self.assertEqual(replay.check(), z3.unsat)

    def test_nonclassical_rectangle_test(self):
        # PR support tests the discrete predicate only, with both orientations.
        rows = ["1010", "0101", "1001", "0110"]
        for extra in [0, 1]:
            p = [[z3.BoolVal(v == "1") for v in r] for r in rows + rows[:2]*extra]
            A, B = coarse.blocks([2]*(2+extra)), coarse.blocks([2, 2])
            s = z3.Solver()
            self.assertEqual(s.check(), z3.sat)
            self.assertIsNone(coarse.rectangle(s.model(), p, A, B, None))
            p[2][2] = z3.BoolVal(True)
            self.assertTrue(coarse.rectangle(s.model(), p, A, B, None))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            coarse.check(dict(alice=[0], bob=[1], rows=[]))


if __name__ == "__main__":
    unittest.main()
