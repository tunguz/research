"""Perturb the comparison inputs in memory after their integrity check."""
import copy
import unittest

import check_bounds as bounds


class ScalarControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.edge, cls.axis = bounds.read_inputs()

    def test_original_inputs(self):
        bounds.cone(self.edge, self.axis)
        bounds.end()
        bounds.outcomes(self.axis)

    def test_altered_inputs(self):
        for block, key, value, reason in (
            ("initial", "max_parameter", "3.4e-90", "taper window"),
            ("initial", "join_width", "1.01e-50", "taper window"),
            ("turn", "q", [".087619201", ".087619202"], "q"),
            ("turn", "k", [".431", ".431"], "k"),
            ("turn", "fyy", "1.01e34", "second derivative"),
            ("direction", "collar", ["101", "1.1e36"], "direction collar"),
            ("direction", "core", ["10001", "1"], "direction core"),
        ):
            with self.subTest(block=block, key=key):
                edge = copy.deepcopy(self.edge)
                edge[block][key] = value
                with self.assertRaisesRegex(ArithmeticError, "^"+reason+"$"):
                    bounds.cone(edge, self.axis)

    def test_wrong_turn(self):
        axis = copy.deepcopy(self.axis)
        axis["phi"] = ["0", "1"]
        with self.assertRaisesRegex(ArithmeticError, "^turn phi$"):
            bounds.cone(self.edge, axis)

    def test_no_strict_curvature_margin(self):
        axis = copy.deepcopy(self.axis)
        axis["windows"]["interior"] = "1.40438"
        with self.assertRaisesRegex(ArithmeticError, "^critical curvature$"):
            bounds.outcomes(axis)


if __name__ == "__main__":
    unittest.main()
