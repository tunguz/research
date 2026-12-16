"""Rational inequalities and algebraic identities for the vertex passage."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from verify_ads_canonical import I


def identities():
    r, g, a, l, p = sp.symbols("R G a L p")
    x, y, z, t, k = sp.symbols("x y z t k")
    h = p - 3 * a
    field = sp.Matrix(
        [
            (3 * g - 1) / 2 - r * r,
            g * a,
            g - 1 + l / 2 - r * a,
            l * h,
            r * p - p * p + 3 * p * a - 3 * a * a,
        ]
    )

    def push(*expr):
        return sp.Matrix(expr).jacobian([r, g, a, l, p])

    f = l * p
    b = l * a
    assert (
        push(f, b) * field
        - sp.Matrix(
            [r * f - 3 * a * b, a * f - 3 * a * b + l * (g - 1 + l / 2) - r * b]
        )
    ).expand() == sp.zeros(2, 1)
    # The finite comparisons in halfline_order.md use the same polynomial
    # evolution and continue it without dividing by pressure.
    energy = g**3 * (
        (4 - l - 6 * g - 6 * a**2) * l**2 + (4 * r + 6 * a) * l * f - 2 * f**2
    )
    assert sp.expand((push(energy) * field)[0]) == 0
    assert sp.expand((push(g**3 * l) * field)[0] - g**3 * f) == 0
    v = sp.Matrix([x, y, z, t, k / l])
    target = [
        3 * y / 2 - 2 * r * x,
        a * y + g * z,
        y + t / 2 - a * x - r * z,
        h * t + k - 3 * l * z,
        (r - p) * k + l * (p * x + (3 * p - 6 * a) * z),
    ]
    tangent = field.jacobian([r, g, a, l, p]) * v
    tangent[4] = l * tangent[4] + h * k
    assert (tangent - sp.Matrix(target)).expand() == sp.zeros(5, 1)
    s = sp.sqrt(5)
    n = (s - 1) / 2
    q = 3 / (2 * (2 + n))
    mat = sp.Matrix(
        [
            [q, n, 0, sp.Rational(1, 4)],
            [sp.Rational(3, 2), 2 * n - 1, 1, sp.Rational(7, 8)],
            [0, 0, 0, 1],
            [-q / (1 + n), 1, 1, -sp.Rational(5, 8)],
        ]
    )
    T = sp.Matrix(
        [
            (s / 15 + sp.Rational(1, 3)) * x
            + (sp.Rational(1, 2) + 3 * s / 10) * z
            - (s / 6 + sp.Rational(1, 3)) * t,
            (sp.Rational(1, 2) + 3 * s / 10) * x
            - 3 * (sp.Rational(1, 4) + s / 20) * z
            + t / 4,
            -x + k / l - 3 * z / 2 + t / 8,
            t,
        ]
    )
    assert sp.simplify(mat * T - sp.Matrix([x, k / l, t, k / l - 3 * z])) == sp.zeros(
        4, 1
    )


def bounds():
    s = I("2.23606797", "2.23606798")
    assert s.lo**2 < 5 < s.hi**2
    n = (s - 1) / 2
    q = I(3) / (2 * (2 + n))
    assert (q / 16 + n / 512 + I(1) / 1024).hi < Q(".039")
    assert ((I("1.5") + q / (1 + n)) / 48 + (2 - 2 * n) / 1536 + I(1) / 512).hi < Q(
        ".042"
    )
    L = Q(1, 256)
    widths = (Q(1, 2), Q(1, 16), Q(11, 32), Q(5, 256))
    base = (
        (".961", "1.039"),
        (".93", "1"),
        ("-.042", ".042"),
        (".97", "1.03"),
        (".9", "1.1"),
        (0, L),
    )
    margins = [Q(10)] * 4
    for signs in product([-1, 1], repeat=4):
        xi, eta, u, w = [a * b for a, b in zip(signs, widths)]
        x = Q(1, 4) + u
        y = Q(1, 2) + xi + eta
        z = Q(1, 2) + n * xi - (1 + n) * eta
        for vals in product(*base):
            R, G, a, H, p, l = map(Q, vals)
            dx = 3 * y / 2 - 2 * R * x
            dy = a * y + G * z
            dz = y + Q(1, 2) - a * x - R * z
            dl = H + w - 3 * l * z
            dw = (R - p) * w + l * (p * x + (3 * p - 6 * a) * z)
            dxi = (dz - dl / 2 + (1 + n) * (dy - dl / 2)) / s
            deta = (n * (dy - dl / 2) - (dz - dl / 2)) / s
            assert dl.lo > Q(".93")
            for i, v in enumerate([dxi, deta, dx - dl / 4, dw]):
                margins[i] = min(margins[i], (widths[i] * dl - signs[i] * v).lo)
    assert all(
        x > y for x, y in zip(margins, map(Q, (".079", ".099", ".106", ".0038")))
    )
    print(
        "PASS normalized cone, strict inward margins >",
        [float(int(x * 10**5)) / 10**5 for x in margins],
    )

    S = Q(1, 2**24)
    K = 3 * S * S / 2
    dK = 12 * S
    G = Q(".93")
    m = Q(1, 2) - Q(1, 2**35)
    assert K < 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    J = K / (G**3 * L**2)
    assert J < Q(1, 2**29)
    dJ = dK / (G**3 * L**2) + J * (3 * Q(17, 16) / G + 2 / L)
    dx = widths[2]
    dz = n * widths[0] + (1 + n) * widths[1]
    du = (s / 15 + I(1) / 3) * dx + (I(1) / 2 + 3 * s / 10) * dz
    dv = (I(1) / 2 + 3 * s / 10) * dx + 3 * (I(1) / 4 + s / 20) * dz
    dw = dx + 3 * dz / 2 + Q(7, 8) + widths[3] / L
    lower = ((5 * n / 128 - Q(".0008")) / Q("1.03") - L * du).lo
    assert lower > Q(".020")
    assert (L * dv + ((1 + n) / 512 + Q(".0012")) / Q(".97")).hi < lower / 2
    assert (L * dw + (Q(1, 512) + Q(".0004")) / Q(".97")).hi < 3 * lower / 2
    assert L * dJ + Q("2.13") * J / Q(".97") < lower / 64
    assert L * dK < lower / 65536
    print("PASS exit bounds")


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable assertions")
    identities()
    bounds()
