"""Optional solver tests. From round43 run python3 -B test_realize.py."""
from fractions import Fraction
import json
from pathlib import Path
import unittest

import z3
import realize
from controls.verify import check_decompositions


HERE = Path(__file__).resolve().parent


def fixture(name):
    return json.loads((HERE / "controls" / (name + ".json")).read_text())


class TestRealization(unittest.TestCase):
    def test_control_weights(self):
        for name in ["cabello", "povm"]:
            with self.subTest(name=name):
                mask, directions = fixture(name), fixture(name + "_rays")
                s, logic = realize.build(mask, directions)
                self.assertEqual(logic, "QF_LRA")
                self.assertEqual(realize.run(s, 5000), "sat")
                model = s.model()

                # Feed recovered weights, rather than reference weights, to a
                # separate standard-library implementation of the frame checks.
                def frames(key):
                    def weight(x, j):
                        p = model.eval(z3.Real(f"w_{key}_{x}_{j}"))
                        return Fraction(p.numerator_as_long(), p.denominator_as_long())

                    return [[(weight(x, j), v) for j, v in enumerate(frame)]
                            for x, frame in enumerate(directions[key])]

                recovered, _ = check_decompositions(frames("alice"), frames("bob"))
                self.assertEqual(recovered, mask)

    def test_pinned_support_and_rank(self):
        mask, directions = fixture("povm"), fixture("povm_rays")
        mask["rows"][0] = "0" + mask["rows"][0][1:]
        self.assertEqual(realize.check(mask, directions=directions), "unsat")
        # Every Bob direction lies in span(e0,e1). No positive definite G.
        axis = [list(pair) for pair in directions["alice"][0][0]]
        pins = {"alice": [directions["alice"][0]],
                "bob": [directions["alice"][0][:2] + [axis]]}
        free = dict(alice=[3], bob=[3], rows=["???"]*3)
        self.assertEqual(realize.check(free, directions=pins), "unsat")

    def test_free_rays_and_smt2(self):
        mask = dict(alice=[3], bob=[3], rows=["1?0", "010", "001"])
        s, logic = realize.build(mask)
        self.assertEqual(logic, "QF_NRA")
        replay = z3.SolverFor(logic)
        replay.from_string(realize.smt2(s, logic))
        self.assertEqual(realize.run(replay, 5000), "sat")
        # The first Alice ray would be in the kernel of G.
        mask["rows"][0] = "000"
        self.assertEqual(realize.check(mask), "unsat")

    def test_common_marginal(self):
        # These two supports are separately possible. The first forces G[0,1]
        # zero, the second forces it nonzero by a single contributing column.
        one = ["100", "010", "001"]
        two = ["110", "010", "001"]
        for rows in (one, two):
            self.assertEqual(realize.check(dict(alice=[3], bob=[3], rows=rows)), "sat")
        both = dict(alice=[3], bob=[3, 3], rows=[x+y for x, y in zip(one, two)])
        self.assertEqual(realize.check(both), "unsat")
        both["rows"][0] = "1001?0"
        self.assertEqual(realize.check(both), "sat")

    def test_free_four_slots(self):
        # Both of the first two Bob columns must point along the first axis.
        # Nonzero repetitions are valid in this fixed-profile backend.
        mask = dict(alice=[3], bob=[4], rows=["1100", "0010", "0001"])
        self.assertEqual(realize.check(mask), "sat")

    def test_invalid(self):
        with self.assertRaises(ValueError):
            realize.check(dict(alice=[3], bob=[4], rows=["???"]*3))
        with self.assertRaises(ValueError):
            realize.check(fixture("povm"), directions=fixture("cabello_rays"))


if __name__ == "__main__":
    unittest.main()
