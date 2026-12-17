"""Check the endpoint support identities and diagnose coverage in the old census.

The census part is a finite-difference diagnostic, with no claim of enclosure.
Run with the standard library, from any directory.
"""

from collections import defaultdict
import csv
from fractions import Fraction
import gzip
from math import log
from pathlib import Path


def check_identities():
    for i in range(1, 11):
        for j in range(1, 9):
            a, b = Fraction(i, 11), Fraction(j, 9)
            for lam in (Fraction(1, 10), Fraction(1), Fraction(4)):
                # r = log(b/a), x = b/(a+b), s = 1/(a+b).
                ar = -a * b * (1 + lam * a) / (a + b)
                br = a * b * (1 - lam * b) / (a + b)
                assert br / b - ar / a == 1
                xr = (a * br - b * ar) / (a + b) ** 2
                sr = -(ar + br) / (a + b) ** 2
                assert sr == lam * xr
                assert (1 - lam * b) * ar + (1 + lam * a) * br == 0
                # Independent first-law computation via kappa and length.
                kappa = b / a
                ell, ellr = 1 / a, -ar / a**2
                lt = Fraction(2, 3) * (1 + ell - ellr)
                rt = Fraction(2, 3) * (1 + ellr / kappa)
                assert lt - rt == -Fraction(2, 3) * lam
                assert a * lt + b * rt == Fraction(2, 3) * (1 + a + b)
                # Third variation correction, with a general tangent probe.
                s = 1 / (a + b)
                assert -s * ar / xr == 1 + lam * a
                assert -s * br / xr == -1 + lam * b
                st, dt, dx = a - b, a + 2 * b, 2 * a - b
                ds = st * dt + lam * dx
                da = -dx / s - a * ds / s
                db = dx / s - b * ds / s
                dot = da * (lt - Fraction(2, 3)) + db * (rt - Fraction(2, 3))
                assert dot == -Fraction(2, 3) * st / s * dt
                if lam <= 1:
                    assert ar < 0 < br
                    assert lt > Fraction(2, 3) and rt > 1
    print("Exact algebra checked at 240 rational triples.")


def census():
    source = Path(__file__).resolve().parents[2] / "census_roots.csv.gz"
    slices = defaultdict(list)
    with gzip.open(source, "rt") as f:
        for row in csv.DictReader(f):
            g, p, h, q = (float(row[k]) for k in ("g", "p", "g_right", "p_right"))
            L, R = log(g * g * p), log(h * h * q)
            slices[int(row["n"]), float(row["K"])].append((L - R, L, R))
    print("Secants of sampled slice maxima, both signs pooled")
    print("n  levels  min ∆D/∆t   max ∆D/∆t   max ∆L/∆t   min ∆R/∆t")
    for n in sorted(set(n for n, _ in slices)):
        maxima = [(log(k), max(slices[m, k])) for m, k in sorted(slices) if n == m]
        secants = [
            tuple((v - u) / (t - s) for u, v in zip(q, w))
            for (s, q), (t, w) in zip(maxima, maxima[1:])
        ]
        d, l, r = zip(*secants)
        print(
            f"{n}  {len(maxima):6}  {min(d):10.5f}  {max(d):10.5f}"
            f"  {max(l):10.5f}  {min(r):10.5f}"
        )


if __name__ == "__main__":
    check_identities()
    census()
