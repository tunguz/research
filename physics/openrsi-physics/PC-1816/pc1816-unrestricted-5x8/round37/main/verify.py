"""Actual marginal proof for reference k in [1/4,3/5]."""
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from chart import bounds as enclosed, TMIN, TMAX
from replay import replay

DOMAIN = (1661, 1661, 858)
BAND = (TMIN, TMAX, F(3, 20))


def bounds(cell, side=0):
    return enclosed(cell, side, *BAND)


if __name__ == "__main__":
    replay(HERE, DOMAIN, bounds, True, "1/4 <= k <= 3/5")
