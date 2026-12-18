"""Rational consequences of four_band.md for fixed-K extrema of F1."""

import sys
from pathlib import Path
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from even_disk_jets import jets

if not __debug__:
    raise RuntimeError("Enable assertions.")


def check():
    b = F(1, 16)
    R, r, e = map(F, (".134", ".042", ".003"))
    drift = F(".4")
    data = {(f, n): d for f, n, d in jets(4, 2)}
    zz, sz, ss = data[0, 2]
    assert F("8.3") + drift < -6 * ss < F("9.2") - drift
    assert F("32.2") + drift < -30 * zz < F("33.1") - drift
    assert 45 * sz**2 < F(".1") ** 2
    assert data[1, 1] == [0, F(-5, 8)]
    zz, sz, ss = data[2, 2]
    assert abs(30 * zz) < F(".386") and abs(6 * ss) < F(".386")
    assert 45 * sz**2 < F(".386") ** 2
    costs = [j * (j - 1) * r ** (j - 2) / R**j for j in range(4, 29)]
    assert max(costs) == costs[0]
    tail = 2 * F(".047") * ((r + e) / R) ** 30 / e**2
    assert F(".386") + max(costs) * F(".007") + tail < F(".86")
    assert F(".86") * r * F("1.415") < F(".052")
    assert F(".86") * r**2 < F(".0016")

    # Coordinates M,u of the same-slope affine solution.
    m0 = F(5, 16)
    m, M = m0 * (1 - b * F(".0016")), m0 * (1 + b * F(".0016"))
    assert F(".3124") < m < M < F(".3126")
    assert (b * (1 - b)) ** 2 < 3 * F(".034") ** 2
    u = F(".034") * r
    assert u < F(".00143")
    assert m0 * b * F(".052") < F(".0011")
    assert m0 * b * F(".86") < F(".017")
    # Affine logarithm P. Bound P_M with signs, then each Hessian entry.
    assert 1 / m + 2 / (m - u) - 2 / (1 - 2 * m) - 2 / (1 - m + u) < 2
    assert 1 / M + 2 / (M + u) - 2 / (1 - 2 * M) - 2 / (1 - M - u) > -2
    assert (
        1 / m**2 + 2 / (m - u) ** 2 + 4 / (1 - 2 * M) ** 2 + 2 / (1 - M - u) ** 2 < 65
    )
    pss = 2 * F(".017") + 65 * F(".0351") ** 2
    psz = 2 * F(".017") + 65 * F(".0351") * F(".0011")

    # Slope term and log-angular mixed derivative.
    assert (F("1.1") - drift * r) ** 2 > F(75, 64)
    assert drift * r < F(".017")
    assert F("1.1") * r < F(".047")
    lss = (F("1.1") ** 2 + F(".047") * drift) / 2
    lsz = (F("1.1") * F(".017") + F(".047") * drift) / 2
    level = F(".9998")
    assert 1 - b**2 * 35 * r * r / 2 > level
    tsz = b**2 / level / 2 + (b**2 * 35 * r / level) ** 2
    assert 2 < F("1.415") ** 2
    assert lss + F("1.415") * pss < F(".85")
    assert lsz + F("1.415") * psz + tsz < F(".08")
    print("PASS mixed Hessian and diagonal bounds")

    # Positive multiplier gives the near-horizontal tangent.
    assert F("33.1") < 4 * F("8.3")
    assert 2 * level * 20 / (3 * F("33.1")) > F(".4")
    w = F(".61")
    assert (F("9.2") * 2 + F(".5")) / (F("32.2") - 1) < w
    assert F(".594") - F(".16") * w - 60 * b * b * w * w > 0

    # Negative multiplier gives the near-vertical tangent.
    k = F(".594") / F("9.2")
    assert 2 * level * k / (3 * b * b) > 11
    t = F(".062")
    assert F(".08") + k / 2 < t * (F("32.2") * k - 60 * b * b)
    w = F(".32")
    assert (F("33.1") * t + F(".5")) / (F("8.3") - t / 2) < w
    assert F(".85") * w * w + F(".16") * w - 7 * k < 0
    print("PASS slice maxima G* < -11 and slice minima G* > 2/5")


if __name__ == "__main__":
    check()
