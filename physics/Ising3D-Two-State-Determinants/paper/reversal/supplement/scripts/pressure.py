"""Exact pressure input through degree 28, with z_30 known only modulo 3."""

from fractions import Fraction
from pathlib import Path

table = Path(__file__).resolve().parents[1] / "boxes" / "pressure.tsv"
with table.open(encoding="ascii") as stream:
    if next(stream).split() != ["n", "f_n"]:
        raise ValueError("Invalid pressure table header")
    values = [Fraction(0)]
    for line in stream:
        n, value = line.split()
        if int(n) != 2 * len(values):
            raise ValueError("Unexpected order in pressure table")
        values.append(Fraction(value))
    if len(values) != 15:
        raise ValueError("Expected exactly the even orders 2 through 28")
PRESSURE = tuple(values)


def target():
    """Return the integers z_n for n=4,6,...,28."""
    z = [j * PRESSURE[j] / 6 for j in range(2, 15)]
    if any(v.denominator != 1 for v in z):
        raise ArithmeticError("nonintegral pressure ratio")
    return [int(v) for v in z]


# Checked via the graph calculation in pressure30.cpp.
Z30_MOD_3 = 0
