"""Radial-gauge independent shape curve at the symmetry plane."""

import csv
import numpy as np
from scipy.optimize import brentq
from numpy.polynomial import Polynomial
from shoot import Recurrence, horizon, basis, synthesize, HERE, E


def curve(obj, targets):
    x = np.array([0.0])
    b = basis(x, obj.n)
    h = horizon(obj.tau, x)[1]
    c = np.stack([h[0, 0]] + [synthesize(row, b)[0, 0] for row in obj.coeff])
    g = np.einsum("pk,kab->pab", c, E)
    r, s = Polynomial(g[:, 3, 3]), Polynomial(g[:, 4, 4])
    w = Polynomial([1, -1]) ** 2
    for target in targets:
        z = 0.0 if target == 1 else brentq(r - target * w, 0, 1 / (1 + obj.scale))
        k = s(z) / w(z)
        slope = (s.deriv()(z) - w.deriv()(z) * k) / (r.deriv()(z) - w.deriv()(z) * target)
        yield (target, k, slope, obj.scale * z / (1 - z))


def run():
    out = []
    for tau in (0, -6, 4):
        for n, N, a in ((48, 22, 1.0), (64, 28, 1.25), (80, 36, 1.35)):
            obj = Recurrence(tau, n, scale=a).extend(N)
            for data in curve(obj, [1, 1.01, 1.05, 1.1, 1.2, 1.3, 1.4, 1.5]):
                out.append([tau, n, N, a, *data])
                if n == 80:
                    print(tau, *["%.12g" % f for f in data], flush=True)
    for tau in (0, -6, 4):
        table = np.array([r[4:] for r in out if r[0] == tau]).reshape(3, -1, 4)
        assert np.max(np.ptp(table, axis=0)) < 1.0e-8
        if tau == 0:
            u, v = table[:, :, 0], table[:, :, 1]
            assert np.max(abs(v - (u + 3.8 / u) / 4.8)) < 1.0e-9
    with (HERE / "shoot_match.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["tau", "angular", "radial", "a", "F_over_FH", "b_over_bH", "slope", "rho"])
        w.writerows(out)


if __name__ == "__main__":
    run()
