"""Exploratory Padé extrapolations of a geometric scalar on the reflection plane.

This calculation never tests the bulk equations near infinity.  Poles and
continuation failures are printed instead of being discarded.
"""

import csv
import mpmath as mp
import numpy as np
from scipy.interpolate import pade
from axes import horizon as axes
from shoot import E, HERE, basis, horizon, synthesize
from shoot_wall import coefficients


def product(x, y):
    return [sum(x[i] * y[j - i] for i in range(j + 1)) for j in range(len(x))]


def power(x, p):
    """Formal power via x d(x^p) = p x^p dx."""
    a = [x[0] ** p]
    for i in range(1, len(x)):
        a.append(sum(((p + 1) * k - i) * x[k] * a[i - k] for k in range(1, i + 1)) / (i * x[0]))
    return a


def reversion(b, f, ratio):
    """Lagrange reversion from z to y = 1 - (1-z)/sqrt(f)."""
    b, f = [list(map(mp.mpf, j)) for j in (b, f)]
    b[0] = f[0] = mp.mpf(1)
    h = power(f, mp.mpf("-.5"))
    w = power([h[k] - h[k + 1] for k in range(len(h) - 1)], -1)
    g = product(b, power(f, -1))
    result = [ratio * g[0]]
    u = [mp.mpf(i) * g[i] for i in range(1, len(g))]
    for i in range(1, len(g)):
        u = product(w, u)
        result.append(ratio * u[i - 1] / i)
    return [float(t) for t in result]


def series(tau, n, N, a):
    x = np.array([0.0])
    b = basis(x, n)
    h = horizon(tau, x)[1]
    c = np.stack([h[0, 0]] + [synthesize(j, b)[0, 0] for j in coefficients(tau, n, N, a)])
    A = np.einsum("pk,kab->pab", c, E)
    f = axes(tau, x)
    with mp.workdps(60):
        return reversion(A[:, 4, 4], A[:, 3, 3], f["b"][0] / f["F"][0] / 4)


def run():
    n, N = 72, 24
    points = (0.15, 0.4, 0.6, 0.7, 0.8, 0.9, 1)
    pairs = ((9, 5), (10, 6), (12, 6), (13, 5), (14, 5), (14, 6), (14, 7), (16, 6), (16, 8))
    rows = []
    kerr = np.zeros(N + 1)
    kerr[:5] = [4.8, -15.2, 22.8, -15.2, 3.8]
    for tau in (0, -6, 4):
        for a in (1.2, 1.65, 2.1):
            terms = series(tau, n, N, a)
            if tau == 0:
                err = np.abs(terms - kerr)
                print("Kerr series drift, through 10 and 24", a, max(err[:11]), max(err))
                assert max(err[:11]) < 1.0e-6
                continue
            for i, j in pairs:
                p, q = pade(terms, j, i)
                roots = [r.real for r in q.r if 0 < r.real <= 1 and abs(r.imag) < 1.0e-7]
                values = [p(y) / q(y) for y in points]
                rows.append([tau, a, i, j, min(roots) if roots else "", *values])
    for tau in (-6, 4):
        selected = [r for r in rows if r[0] == tau]
        stable = [r[5:] for r in selected if r[4] == ""]
        print(
            "tau",
            tau,
            "positive real denominator root",
            len(selected) - len(stable),
            "of",
            len(selected),
        )
        print("range among remaining extrapolants", np.min(stable, axis=0), np.max(stable, axis=0))
    with (HERE / "shoot_pade.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            ["tau", "a", "p", "q", "first_positive_pole"] + ["y_" + str(y) for y in points]
        )
        writer.writerows(rows)


if __name__ == "__main__":
    run()
