"""Arb exclusion of four asymmetric stationary points as possible maxima.

Reuses the validated jet and matching calculations of hessian_census.cert.py.
Run with python-flint 0.6.0 and assertions enabled.
"""

import runpy
import sys
from pathlib import Path

from flint import arb as B, arb_mat as Mat
from hessian_nodal import march

FILE = Path(__file__).resolve()
base = runpy.run_path(str(FILE.with_name("hessian_census.cert.py")))
kkt, mv, norm_mat = base["kkt"], base["mv"], base["norm_mat"]


def tilted(x):
    (E, M, f, e), info = base["calc"](x, 116)
    h = info[-1]
    return (E, M, f - (h * (1 - h)).log() * 2 / 3, e), info


def nodal(n, x, a, b):
    g, p, G, P, K = [z.exp() for z in x[:5]]
    cut = B(1) / 512
    l, wl, _, u = march(g, p, K, a, cut, B(2) ** -15)
    r, wr, _, v = march(G, P, K, b, 2 - cut, B(2) ** -3)
    assert wl < 0 and wr * (-1) ** n > 0
    assert all(i.overlaps(s * j) for i, j, s in zip(u, v, [1, -1, 1, -1, -1, 1]))
    assert l + r == n + 1
    print("G'' zeros", l, r, "W zeros", n, "negative left sign", flush=True)


def verify(n):
    rows = FILE.with_name("tilt_search.txt").read_text().splitlines()
    (data,) = [z.split()[1:] for z in rows if int(z.split()[0]) == n]
    center = [B(t).mid() for t in data]
    assert len(center) == 10
    radius = B(2) ** -145
    box = [v + B(0, radius) for v in center]
    center_data, _ = tilted(center)
    f0, Jac0, _ = kkt(center_data, mv(center[6:]))
    vals, info = tilted(box)
    _, Jac, H = kkt(vals, mv(box[6:]))
    pre = Jac0.inv()
    I = Mat([[int(i == j) for j in range(10)] for i in range(10)])
    correction = norm_mat(pre * f0)
    contraction = norm_mat(I - pre * Jac)
    print(
        "order",
        n,
        "step",
        correction.str(6),
        "contraction",
        contraction.str(6),
        flush=True,
    )
    assert correction < radius / 10 and contraction < B("0.1")
    _, M, f, _ = vals
    D = Mat([[M[i, j] for j in range(2, 6)] for i in range(4)])
    assert abs(D.det()) > 0
    dt = D.solve(Mat([[-M[i, j] for j in range(2)] for i in range(4)]))
    T = Mat(
        [[B(1), B(0)], [B(0), B(1)]] + [[dt[i, j] for j in range(2)] for i in range(4)]
    )
    Hess = T.transpose() * H * T
    assert Hess.det() < 0
    a, b, h, length, kv, L, hj = info
    chart = Mat([[z.d[i, 0] for i in range(6)] for z in (L, hj)]) * T
    assert h > B("0.5") and abs(chart.det()) > 0
    inv = chart.inv()
    S = inv.transpose() * Hess * inv
    print(
        "K",
        box[4].exp().str(18),
        "h",
        h.str(18),
        "ell",
        length.str(18),
        "F_1",
        f.v.str(12),
        flush=True,
    )
    print("Hessian in ell,h", S.str(10), "det", S.det().str(10), flush=True)
    assert S.det() < 0
    assert S[0, 0] * (-1 if n in (2, 3) else 1) > 0
    assert S[1, 1] * (-1 if n == 2 else 1) > 0
    if n == 2:
        assert S[0, 0] + 2 * S[0, 1] + S[1, 1] > 400
    nodal(n, box, a, b)
    print("PASS asymmetric saddle at order", n, flush=True)


if __name__ == "__main__":
    for order in map(int, sys.argv[1:]) if sys.argv[1:] else range(2, 6):
        verify(order)
