"""Negative controls on the arithmetic comparisons after file integrity checks."""
import copy
from fractions import Fraction as Q
import json
import unittest

import check_inputs as ck


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = {
            key: json.loads((ck.REVIEW / path).read_bytes())
            for key, path in (
                ("axis", "retention-independent/axis.json"),
                ("spectral", "spectral-independent/certificate.json"),
                ("phase", "trial-independent/phase.json"),
            )
        }
        ck.check(**cls.inputs)

    def test_altered_premises(self):
        cases = (
            ("phi", ("phase", "phi"), ["0", "0"]),
            ("section jets", ("axis", "jets", "f1"), ["160.54", "160.55"]),
            ("reference collar", ("axis", "collar", "Jx_upper"), "8689"),
            ("anchored count and multiplier", ("spectral", "circle", "exterior_rank"), 4),
            ("transverse direction", ("spectral", "dominant", "tangent"), "1.85e-17"),
            ("reference windows", ("axis", "windows", "arrival"), "0"),
        )
        for reason, path, replacement in cases:
            with self.subTest(path=path):
                data = copy.deepcopy(self.inputs)
                block = data
                for key in path[:-1]:
                    block = block[key]
                block[path[-1]] = replacement
                with self.assertRaisesRegex(ValueError, "^" + reason + "$"):
                    ck.check(**data)

    def test_invalid_margins(self):
        cases = (
            ("collar", "1.001e-50", "2.87", "2.88"),
            ("reserved output", "1e-50", "2.86", "2.88"),
            ("maximum reach", "1e-50", "2.87", "5"),
        )
        for reason, width, lower, upper in cases:
            with self.subTest(reason=reason):
                with self.assertRaisesRegex(ValueError, "^" + reason + "$"):
                    ck.margins(Q(width), Q("3.037863"), Q("3.037864"), Q(lower), Q(upper))


if __name__ == "__main__":
    unittest.main()
