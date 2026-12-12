"""Spectra within 1/20 of (5,6,10) at determinant 300, 0 <= reference k <= 1/4."""
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from chart import bounds as enclosed
from replay import replay

DOMAIN = (1115, 1115, 680)  # actual coupling and imbalance limits in thousandths
BAND = (F(0), F(41, 160), F(1, 16))


def bounds(cell, side=0):
    return enclosed(cell, side, *BAND)


if __name__ == "__main__":
    replay(HERE, DOMAIN, bounds, False, "0 <= k <= 1/4")
