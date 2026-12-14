"""Exact identities and rational bounds for UNIFORM_SHOT.md and FIXED_AXIS.md."""

from fractions import Fraction as Q
from sympy import symbols, diff, cancel, factor

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def identities():
    g, y, z, w, q, R = symbols("g y z w q R", nonzero=True)
    c = 6 * g - 2
    vals = [g, y, z, w, q, R]
    rhs = [y, z, g * w, (-3 * R * w - 10 * z) / q**2, R / (2 * q), c]

    def dx(f):
        return sum(diff(f, u) * v for u, v in zip(vals, rhs))

    def ds(f):
        return q * dx(f)

    t = q**2 / R**2
    H = 1 - 2 * c * t

    def dt(f):
        return R * dx(f) / H

    a, d, h = R * y, R**2 * z, R * w / z
    for lhs in [
        dt(t) - 1,
        H * dt(g) - a,
        H * dt(a) - c * a - d,
        H * dt(d) - (2 * c + g * h) * d,
        H * (t * dt(h) + 3 * h) + 10 + t * (5 * c * h + g * h**2),
    ]:
        assert cancel(lhs) == 0

    r, A, u, v = R / q, q * y, q**2 * z, -(q**3) * w
    for lhs in [
        ds(r) - c + r**2 / 2,
        ds(g) - A,
        ds(A) - r * A / 2 - u,
        ds(u) - r * u + g * v,
        ds(v) - 10 * u + 3 * r * v / 2,
        a - r * A,
        d - r**2 * u,
        v + u * h / r,
    ]:
        assert cancel(lhs) == 0
    W = dx(dx(w)) + 4 * R * dx(w) / q**2
    assert cancel(W - (6 - 28 * g) * w / q**2) == 0
    Y = q ** Q(1, 2) * v
    V = Q(35, 2) * g - Q(5, 2) - Q(35, 16) * r**2
    assert cancel(ds(Y) - q ** Q(1, 2) * (10 * u - 5 * r * v / 4)) == 0
    assert cancel(ds(ds(Y)) + V * Y) == 0
    print("PASS regular ratio, both sections, divided mode and angular potential")

    # The angular polynomial is meaningful even at P=0.
    P = g * dx(q**2 * y / g) + 2 * g * (1 - g)
    ang = g * (P * dx(q**2 * dx(P)) - q**2 * dx(P) ** 2) - 2 * g**2 * P**2 + P**3
    ang = cancel(ang)
    assert cancel(dx(ang)) == 0
    p = y + 2 * g * (1 - g)
    assert factor(ang.subs({q: 0, R: 1}) - 2 * g * p * (z + 2 * (1 - g) * (p - g))) == 0
    print("PASS conserved angular expression and unit-slope jet")

    f, b, L, J, rr = symbols("f b L J rr")
    p = 2 * f + b
    D = 6 * g + L + J - 4
    Z = f * f + f * b + b * b
    assert (
        cancel(
            (p - 2 * rr) ** 2 / 4
            + 3 * (f - p / 2) ** 2
            + 6 * g
            + L
            + J
            - rr**2
            - 4
            - (Z + D - rr * p)
        )
        == 0
    )
    LL = 2 * g - 2 + L
    ff = LL - rr * f / 2
    S = f * f - rr * f + LL
    flow = [g * f, L * (b - f), ff, c - rr**2 / 2]
    vel = sum(diff(S, x) * y for x, y in zip([g, L, f, rr], flow))
    assert (
        cancel(vel - (2 * f - rr) * ff + (c - rr**2 / 2) * f - 2 * g * f - L * (b - f))
        == 0
    )
    assert cancel(V - 35 * ds(r) / 8 - Q(5, 12) - Q(35, 24) * (L + J - D)) == 0
    print("PASS completed square and length comparison identity")


def fixed_axis():
    """Fixed-pair identities in FIXED_AXIS.md, including (7) and the sign test."""
    g, p, K = symbols("g p K", positive=True)
    pc = 2 * g * (1 - g)
    k = 8 * g**3 * (1 - g) ** 2 * (1 - 2 * g)
    B = g**2 * pc
    aff = 4 * g * p * (1 - g) * (p - g)
    lower = g * p**2 * (4 - 6 * g - p / g)
    D = 6 * g + p / g + K / (g * p**2) - 4
    central = {p: pc, K: k}
    for identity in (
        diff(k, g) + 8 * g**2 * (1 - g) * (3 * g - 1) * (3 - 4 * g),
        diff(B, g) - 2 * g**2 * (3 - 4 * g),
        diff(g**3 * (4 - 6 * g), g) - 12 * g**2 * (1 - 2 * g),
        aff.subs(central) - k,
        lower.subs(central) - k,
        D - (K - lower) / (g * p**2),
        aff - lower - p * (p + 2 * g) * (p - pc),
        diff(D, g).subs(central) - 2 * (6 * g - 2) / g,
        diff(D, p).subs(central) - (6 * g - 2) / pc,
        diff(D, K) - 1 / (g * p**2),
    ):
        assert cancel(identity) == 0
    assert k.subs(g, Q(7, 20)) == Q(".04347525")
    assert pc.subs(g, Q(7, 20)) == Q(91, 200)
    print("PASS fixed-axis localization, stable linearization, sign and central limit")


def bounds():
    t = Q(1, 1024)
    H = 1 - 28 * t
    inv = 1 / H
    size = [2, 10, 80, 4]
    # Bounds for the four numerators including the constant -10.
    mag = [10, 14 * 10 + 80, (2 * 14 + 2 * 4) * 80, 10 + t * (5 * 14 * 4 + 2 * 4**2)]
    change = [
        10,
        12 * 10 + 14 * 10 + 80,
        (2 * 12 + 2 * 4 + 2 * 4) * 80 + mag[2],
        t * (5 * 12 * 4 + 5 * 14 * 4 + 2 * 4**2 + 2 * 2 * 4 * 4),
    ]
    drift = [mult * v * inv for mult, v in zip([t, t, t, Q(1, 3)], mag)]
    assert drift[0] < Q(1, 80) and drift[1] < Q(".23") and drift[2] < 3 and drift[3] < 4
    assert t * ((5 * 14 * 4 + 2 * 4**2) + 280) * inv / 3 < Q(".2")
    for initial, dr, cap in zip([Q("1.25"), 7, 64, 0], drift, size):
        assert initial + dr < cap
    lips = [
        m * (v * inv + u * 24 * t * inv**2) / z
        for m, u, v, z in zip([t, t, t, Q(1, 3)], mag, change, size)
    ]
    assert max(lips) < Q(1, 8)
    # Unit-slope reconstruction and small-end positivity.
    assert 14 * inv * t < Q(1, 2)
    assert t * inv / (1 - 14 * inv * t) < Q(1, 512)
    assert 8 * inv * t < Q(1, 2)
    assert 2 * inv / 32 < 1
    print("PASS forward and backward endpoint contractions, Lipschitz <", Q(1, 8))
    # Middle polynomial state enclosure in the band |r| <= 32.
    assert 32**2 + 4 == 1028 and 1028 < 33**2
    assert Q(130, 2) + 19 < 85 and 1028 < 3 * 19**2
    assert 85**2 + 32 * 85 + 1030 < 11000
    assert (85 + 32) * 11000 + (2 * 85 + 32) * (1030 + 16 * 85) + (
        4 + 32**2 // 2
    ) * 85 + 2 * 85 + 1028 * (38 + 85) < 2200000
    assert 13 * 43 < 560 and 169 < 43 * 4
    assert (Q(22, 7)) ** 2 * 15 < 13**2
    assert Q(12, 5) * 13 < 32 and Q(12, 5) * Q(35, 8) < 11
    assert Q(12, 5) * (Q(35, 8) * 6 + Q(35, 24) * 28) + 4 < 166
    print("PASS state box and length 32(n+1) + 166 + 11 log(560/K)")


if __name__ == "__main__":
    identities()
    bounds()
    fixed_axis()
