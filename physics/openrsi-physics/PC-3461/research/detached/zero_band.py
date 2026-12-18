"""Certified full angular band at order zero. See zero_band.md."""

from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from odd_extend_bounds import root
from odd_extend_jets import frac
from odd_maximum import X, Q, mean
from zero_disk import m, B, seed
import zero_wide as wide

if not __debug__:
    raise RuntimeError("Enable assertions.")

EPS = F(1, 100)
STEPS = [
    (None, 49, None, 0, 12, 8),
    (None, 49, None, 20, 0, 20),
    (415, 49, 538, 34, 0, 12),
    (300, 49, 538, 50, 0, 12),
    (224, 49, 538, 69, 0, 12),
    (185, 49, 538, 90, 0, 12),
    (165, 49, 538, 100, 0, 12),
    (148, 49, 538, 111, 0, 12),
    (145, 49, 505, 120, 0, 12),
    (140, 49, 490, 126, 0, 12),
    (135, 49, 460, 145, 0, 12),
    (130, 49, 420, 179, 0, 12),
    (110, 49, 360, 210, 0, 12),
    (100, 49, 300, 246, 0, 12),
]


def bounds():
    t = 1 - EPS * F(".335")
    assert 0 < t**3 < 1 - EPS
    tau = (1 - t) / (t - F(19, 44))
    rmax = (1 - 8 * frac(m) / (3 * (1 + tau))) / B
    assert F(1, 8) / (2 * frac(m) ** 3 * (1 - frac(m))) < wide.exp_low(F("2.1"))
    j = Q(8 * 77, 7 * 1250) * (5 + 45 * X**2 + 15 * X**4 - X**6)
    j0 = mean(j)
    assert frac(j0) == F(1408, 875) and j0 - j(0) < 3 and j(1) - j0 < 3
    moments = [abs(frac(mean((j - j0) ** k))) for k in range(33)]

    def rhs(delta):
        r = 3 * EPS / delta
        assert 0 < r < 1
        err = sum((EPS / delta) ** k * moments[k] / k for k in range(2, 33))
        err += (EPS / delta) ** 32 * moments[32] * r / (33 * (1 - r))
        return delta * err

    rows = []
    for row in STEPS:
        h, g, y, a, c, d = [F(v, 256) if v is not None else v for v in row]
        assert rmax < wide.exp_low(g)
        rows.append((wide.exp_low(h) if h is not None else None, y, a, c, rhs(d)))

    def common(lo):
        return EPS * frac(j0) * (1 - F(3, 4) * lo) / (1 - EPS)

    none, psi, a, c, rem = rows[0]
    assert none is None and psi is None and a == 0 and c > 0
    assert -tau > F(-6, 1000)
    assert (common(F(".22")) + rem) / c < F(75, 44) * F(".22")
    variance = 0
    counts = [0] * len(rows)
    counts[0] = 226
    for k in range(-6, 220):
        lo, hi = F(k, 1000), F(k + 1, 1000)
        t2 = max(lo, -hi, 0) ** 2
        V = F(75, 44) * hi + common(lo) / frac(j0)
        if V < 0:
            continue
        y = F("2.1")
        for _ in range(6):
            y = min(y, F(30, 11) * hi + root(3 * V / (F(3, 8) - y / 32)))
        U = None
        for i, (eh, psi, a, c, rem) in enumerate(rows[1:], start=1):
            assert c == 0 and a > 0
            if psi is not None and y > psi:
                continue
            if eh is not None:
                assert U is not None
                if (1 - F(9, 5) * (hi + root((U - t2) / 3))) * eh <= 1:
                    continue
            val = (common(lo) + rem) / a
            U = val if U is None else min(U, val)
            counts[i] += 1
            if U < t2:
                break
        variance = max(variance, U - t2)
    print("Applicable bins by stage", counts)
    assert variance < F(".019") < F(1, 49)
    print(
        "PASS centered variance capture",
        frac(m) * root(variance),
        "K cutoff",
        frac(seed) * (1 - EPS),
        flush=True,
    )


if __name__ == "__main__":
    bounds()
    wide.STEPS = STEPS
    for i in range(len(STEPS)):
        wide.matrix(i)
