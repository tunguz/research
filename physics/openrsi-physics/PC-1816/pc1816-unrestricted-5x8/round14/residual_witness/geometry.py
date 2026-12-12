"""Rational interval projectors for the positive-width residual witness."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
GRID = HERE.parents[1] / "round13/order5_h51/grid"
sys.path.insert(0, str(GRID))
from supports import D, S, quantized
from f3_geometry import (
    Interval,
    O,
    Z,
    num,
    one,
    zero,
    mul,
    plus,
    conj,
    scale,
    perp,
    outer,
)

CENTER = (F(2, 7), F(3, 10), F(1, 3), F(1, 16))
SIGN = 1
ROW = {
    "unitary": {
        "kind": "ckm",
        "sc": SIGN,
        "half_angle_fractions": list(map(str, CENTER)),
    },
    "diagonal_weights": [1, 1, 1],
}


def interval(a, b):
    return Interval(
        a.numerator * S // a.denominator, -((-b.numerator * S) // b.denominator)
    )


def rays(radius, centre=CENTER):
    def angles(t):
        lo, hi = t - radius, t + radius
        assert 0 <= lo <= hi <= 1
        return interval(
            (1 - hi * hi) / (1 + hi * hi), (1 - lo * lo) / (1 + lo * lo)
        ), interval(2 * lo / (1 + lo * lo), 2 * hi / (1 + hi * hi))

    (a, A), (b, B), (c, C), (d, e) = map(angles, centre)

    def mix(x, y):
        return plus(mul((x, zero), (d, e)), (y, zero))

    U = [
        [mix(-c * A, -C * B * a), mix(c * a, -C * B * A), (C * b, zero)],
        [(b * a, zero), (b * A, zero), (B, zero)],
        [mix(C * A, -c * B * a), mix(-C * a, -c * B * A), (c * b, zero)],
    ]
    c5 = (num(5).sqrt() - one) / num(4)
    z = (c5, (one - c5 * c5).sqrt())
    roots = [O]
    for _ in range(4):
        roots.append(mul(roots[-1], z))
    axes = [tuple(O if i == j else Z for i in range(3)) for j in range(3)]
    return axes + [
        tuple(mul(U[i][j], roots[(i * k) % 5]) for i in range(3))
        for k in range(5)
        for j in range(3)
    ]


def plane_column(rr, p, d, a, b, cyclic=False):
    # The frozen round-thirteen mesh sorts the other two outcomes. A custom
    # sample can use cyclic order to specify its two orthonormal columns.
    i, j = divmod(p, 3)
    basis = rr[3 * i : 3 * i + 3]
    if cyclic:
        u, v = basis[(j + 1) % 3], basis[(j + 2) % 3]
    else:
        u, v = [r for k, r in enumerate(basis) if k != j]
    q = [
        plus(x, y) for x, y in zip(scale((num(d), zero), u), scale((num(a), num(b)), v))
    ]
    n = num(d * d + a * a + b * b)
    entries = [mul(x, conj(x))[0] / n for x in q]
    for k, l in combinations(range(3), 2):
        entries.extend(v / n for v in mul(q[k], conj(q[l])))
    return quantized(entries)


def table(radius, centre=CENTER):
    rr = rays(radius, centre)
    result = [
        quantized(outer(perp(rr[i], rr[j]))) for i, j in combinations(range(18), 2)
    ]
    mesh = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 1)]
    mesh.extend(
        q
        for q in product((1, 2), range(-2, 3), range(-2, 3))
        if q not in mesh and (q[1] or q[2])
    )
    for i in range(18):
        result.extend(plane_column(rr, i, *q) for q in mesh)
    return len(mesh), result, rr
