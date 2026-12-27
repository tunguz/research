"""Post-authentication negative controls for the weak-cone interface."""

from copy import deepcopy
from fractions import Fraction as Q
import unittest
from unittest.mock import patch

import check_cuts as cuts
import check_strips as contact


class NegativeControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = cuts.inputs()
        cls.caps = cuts.budgets(cls.data)
        cls.trace = list(cuts.guards())

    def test_ties_to_even(self):
        self.assertEqual(cuts.binary(str(1+Q(1, 2**53))), 1)
        self.assertEqual(cuts.binary(str(1+Q(3, 2**53))), 1+Q(1, 2**51))

    def test_reached_strip_table(self):
        self.assertEqual([list(row[:4]) for row in contact.STRIPS], cuts.STRIPS[:5])

    def test_overstated_margin(self):
        rows = (contact.STRIPS[0][:4]+(80,),) + contact.STRIPS[1:]
        with patch.object(contact, "STRIPS", rows), self.assertRaisesRegex(ArithmeticError, "contact"):
            contact.main()

    def test_clean(self):
        n, _, _, q, w, peak = cuts.late(self.data, self.caps, iter(self.trace))
        self.assertEqual((n, q[1], w[1], peak[1]), (42080, (5, 0), (3, 0), (9, 7, "m9:89")))

    def altered(self, path, value):
        obj = result = deepcopy(self.data)
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = value
        return result

    def bad_early(self, path, value, reason):
        with self.assertRaisesRegex(ValueError, reason):
            cuts.budgets(self.altered(path, value))

    def bad_late(self, path, value, reason):
        with self.assertRaisesRegex(ValueError, reason):
            cuts.late(self.altered(["flow/paths", 0]+path, value), self.caps, iter(self.trace))

    def bad_trace(self, row, field, value, reason):
        trace = self.trace.copy()
        trace[row] = trace[row].copy()
        trace[row][field] = value
        with self.assertRaisesRegex(ValueError, reason):
            cuts.late(self.data, self.caps, iter(trace))

    def test_early_range(self):
        self.bad_early(["window/certificate", "negative", "edges", 0, "q"], "8.5e-8", "tolerances")

    def test_bad_cancellation(self):
        self.bad_early(["boundary/edge", "turn", "fy"], ["0", "0"], "endpoint cancellation")

    def test_bad_face(self):
        self.bad_early(["boundary/edge", "face", "grid_errors", "k"], "2e-14", "Fourier tail")

    def test_wrong_padded_strip(self):
        self.bad_early(["boundary/edge", "face", "padded", "rows", 2, 1], ".14999", "strip")

    def test_predecessor_flag(self):
        self.bad_early(["flow/predecessor", "domain", 9], "1", "joint strip")

    def test_cut_flag(self):
        self.bad_early(["flow/cut_negative", "domain", 9], "1", "joint strip")

    def test_cut_upper_edge(self):
        self.bad_early(["flow/cut_negative", "domain", 7], ".52", "joint strip")

    def test_omitted_terminal_cell(self):
        self.bad_early(["flow/predecessor", "input", 1], ["0"]*1023, "terminal cells")

    def test_predecessor_residual(self):
        self.bad_early(["reset/proposal", "graph", "wave", 0], "1e-14", "reset step")

    def test_missed_launch_error(self):
        self.bad_early(["reset/transfer", "computed", "negative", 0], "0", "launch budget")

    def test_phase_gap(self):
        self.bad_early(["reset/transfer", "steps", "negative", 1, "x", 0], "21/64", "phase group")

    def test_duplicate_path(self):
        self.bad_late(["bin"], 1, r"\(0, 0\)")

    def test_late_joint_flag(self):
        self.bad_late(["peak", 17], 1, "joint strip")

    def test_broken_radius(self):
        self.bad_late(["edge", 2], 0, "terminal enclosure")

    def test_wrong_prefix(self):
        self.bad_trace(0, 5, "64", "guard schedule")

    def test_wrong_suffix(self):
        self.bad_trace(120, 4, "1", "guard schedule")

    def test_equal_guard(self):
        self.bad_trace(0, 9, self.trace[0][8], "strict guard")

    def test_uncovered_radius(self):
        self.bad_late(["edge", 3], ".049", "radius")

    def test_nonweak_terminal(self):
        self.bad_late(["edge", 0], ".35", "weak cut")

    def test_derivative(self):
        self.bad_late(["edge", 1], 5, "weak cut")


if __name__ == "__main__":
    unittest.main()
