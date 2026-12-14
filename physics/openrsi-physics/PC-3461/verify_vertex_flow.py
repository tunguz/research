"""Exact identities and inequalities for the A+ cone. Replays use vertex_flow.py."""

from pathlib import Path
from hashlib import sha256

import sympy as sp

import verify_axis_adjoint
import vertex_flow

r = sp.Rational


def cone():
    s = sp.sqrt(5)
    n = (s - 1) / 2
    a = 3 / (2 * (2 + n))
    M = sp.Matrix(
        [
            [a, n, 0, r(1, 4)],
            [r(3, 2), 2 * n - 1, 1, r(7, 8)],
            [0, 0, 0, 1],
            [-a / (1 + n), 1, 1, -r(5, 8)],
        ]
    ).applyfunc(sp.radsimp)
    inv = M.inv().applyfunc(lambda x: sp.radsimp(sp.simplify(x)))
    u, v, w, ell, j = X = sp.symbols("u v w l j")
    R, p, L, H = M * sp.Matrix([u, v, w, ell]) + sp.Matrix([1, 1, 0, 1])
    Z = (p * p + p * H + H**2) / 3
    f = sp.Matrix(
        [
            r(1, 2) - R**2 + R * p - L / 4 - j / 4 - Z / 2,
            R * p - Z,
            L * H,
            1 - L - R * H + j / 2,
        ]
    )
    ff = (inv * f - sp.diag(n, -1 - n, -1, 1) * sp.Matrix(X[:4])).applyfunc(sp.expand)
    G = (4 - L - j + 4 * R * p - 2 * Z) / 6

    def mag(y, rs):
        return sum(
            abs(c) * sp.prod(r0**k for k, r0 in zip(m, rs))
            for m, c in sp.Poly(sp.expand(y), *X).terms()
        )

    rad = [r(1, 16), r(1, 512), r(1, 512), r(1, 256), r(1, 2048)]
    dr = [1, r(1, 16), r(1, 16), r(1, 128), r(1, 512)]

    def diff(expr):
        return sum(mag(expr.diff(x), rad) * d for x, d in zip(X, dr))

    assert inv == sp.Matrix(
        [
            [s / 15 + r(1, 3), r(1, 6) + s / 10, -s / 6 - r(1, 3), -s / 10 - r(1, 6)],
            [r(1, 2) + 3 * s / 10, -r(1, 4) - s / 20, r(1, 4), s / 20 + r(1, 4)],
            [-1, r(1, 2), r(1, 8), r(1, 2)],
            [0, 0, 1, 0],
        ]
    )
    for expr, limit in zip(
        [H - 1, p - 1, G - 1 - u, *ff[:3]],
        [".03", ".10", ".004", ".0008", ".0012", ".0004"],
    ):
        assert mag(expr, rad) < r(limit)
    for expr, limit in zip([H, p, *ff[:3]], [".49", "1.59", ".021", ".035", ".005"]):
        assert diff(expr) < r(limit)
    assert n - r(".021") > r(".59")
    assert (1 + n) / 512 > r(".0012") and r(1, 512) > r(".0004")
    assert -1 / r(16) + r(".035") < r(".59") / 16
    assert -r("1.87") / 512 + r("2.08") / 2048 < 0
    assert r("1.03") * 2 / 4 + r(".49") < 2 * r(".59")
    print(
        "PASS exact A+ eigenbasis, nonlinear bounds, inward faces and cone inequalities"
    )


def physical():
    R, G, a, L, p, J = sp.symbols("R G a L p J")
    H = p - 3 * a
    Z = (p * p + p * H + H**2) / 3
    X = [R, G, a, L, p, J]
    F = [
        (3 * G - 1) / 2 - R * R,
        G * a,
        G - 1 + L / 2 - R * a,
        L * H,
        R * p - p**2 + 3 * a * p - 3 * a * a,
        J * (3 * a - 2 * p),
    ]

    def D(x):
        return sp.expand(sum(x.diff(z) * f for z, f in zip(X, F)))

    constraint = 4 - L - J + 4 * R * p - 2 * Z - 6 * G
    assert D(G**3 * L**2 * J) == 0
    assert sp.expand(D(p) - R * p + Z) == 0
    assert sp.expand(2 * (D(H) - (1 - L - R * H + J / 2)) - constraint) == 0
    assert (
        sp.expand(
            4 * (D(R) - (r(1, 2) - R * R + R * p - L / 4 - J / 4 - Z / 2)) + constraint
        )
        == 0
    )
    assert D(constraint) == 0 or sp.rem(D(constraint), constraint, J) == 0
    m = r(511, 1024)
    assert 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) > r(1, 256) ** 2 / 2048
    assert r(1, 256) ** 2 / 2048 > 8 * r(1, 2**24) ** 2
    assert (1 + r(5, 2) * (2 + r(3, 2) * 24)) / 2 == 48
    assert set(vertex_flow.tiles()) == {(1, j) for j in range(-1, 16)} | {
        (0, w, 24, j, i)
        for w, (lo, h) in enumerate([(789, 793), (1299, 1303)])
        for j in range(2 * lo, 2 * h)
        for i in range(16)
    }
    print(
        "PASS six physical equations, angular bounds, and closed entry and exit panels"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify_axis_adjoint.check()
    physical()
    cone()
    path = Path(__file__).with_name("vertex_flow_tiles.txt")
    vertex_flow.audit(path.read_text().splitlines())
    print("Record", sha256(path.read_bytes()).hexdigest())
