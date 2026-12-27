"""In-memory negative controls. No saved trace or project input is modified."""
import csv
import gzip
from pathlib import Path
import unittest

from check_guards import audit
from check_handoff import inputs, recurrence


def attempts():
    with gzip.open(Path(__file__).with_name('strict-guards.csv.gz'), 'rt') as f:
        next(f)
        yield from csv.reader(f)


class Controls(unittest.TestCase):
    def test_equality_is_not_a_strict_guard(self):
        def altered():
            rows = attempts()
            row = next(rows)
            row[-1] = row[-2]
            yield row
            yield from rows
        with self.assertRaisesRegex(ArithmeticError,'exceeds guard'):
            audit(altered())

    def test_rejection_relabelled_as_success(self):
        def altered():
            for row in attempts():
                if row[7] == '2':
                    row[7] = '0'
                yield row
        with self.assertRaisesRegex(ArithmeticError,'exceeds guard'):
            audit(altered())

    def test_missing_chart(self):
        rows = attempts()
        next(rows)
        with self.assertRaisesRegex(ArithmeticError,'prefix'):
            audit(rows)

    def test_out_of_domain_predecessor_gain(self):
        data = inputs()
        data['reset/transfer']['columns']['graph']['gain']['input'] = '1600'
        with self.assertRaisesRegex(ValueError,'predecessor domain'):
            recurrence(data)


if __name__ == '__main__':
    unittest.main()
