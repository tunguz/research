"""Complex bounds and entropy projection for EVEN_DISK.md. See also even_disk_jets.py."""

from fractions import Fraction as Q

from all_attachment import b, bounds, k, low, norm, sqrt
from angular_orders import seed
from even_attachment import data

if not __debug__:
    raise RuntimeError("Use assertions.")


def check(n, radius, h_price, entrance, inner):
    j = n + 3
    r, _, _, _, _, d, e, _, V, B = bounds(min(j, 8))
    w, C, _, weight, _, _ = data[n]
    gb = b(j)
    gq = 1 - gb
    gm = gq / 3
    assert w == {4: Q(1, 1000), 6: Q(1, 2500)}[n]
    # Bounds of ALL_ATTACHMENT §3 for these two complex charts.
    R = r + Q(".001")
    assert radius * j < R
    N = norm(R, B) / j
    A = N * norm(1, V)
    H = d * A
    DEN = 1 - e * A
    assert H < h_price and DEN > 0
    P = gq * (H + N / low(3))
    assert P < 1 and 2 * P / (1 - P) < 1
    # M is a proposed upper bound on ||E||_infty, via the first jet.
    M = Q(".34") / gb
    d3 = k(j) * radius * (1 + gb * M) * norm(1, V) / DEN
    assert H + sqrt(8) * N + d3 / low(80) < M
    gp = gm * (1 + gb * M)
    inv = 1 / (gm * (1 - gb * M))
    d1 = sqrt(6 * N**2 + d3 * d3 / 60)
    d2 = sqrt(24 * N**2 + d3 * d3 / 6)
    u, v, t = [
        3 * gm * gb * val / low(Q(".75") ** i) for i, val in enumerate((d1, d2, d3), 1)
    ]
    a = gb * (1 + P)
    y = gb * (1 + 4 * gq * norm(H, N))
    h = 2 * gb * (1 + gq * M)
    p = y * u + a * v + a * u * u * inv + 2 * gp * (1 + gp)
    dp = (
        h * u
        + 2 * y * v
        + a * t
        + y * u * u * inv
        + 2 * a * u * v * inv
        + a * u**3 * inv**2
        + 2 * u * (1 + 2 * gp)
    )
    U = u * inv
    cap = (
        gp
        * (
            y * (2 * U * p * p + p * dp)
            + a * (U * U * p * p + U * p * dp + dp * dp)
            + (4 + 6 * gp) * p * p
        )
        + p**3
    )
    assert (cap / seed(n) + 1) / gb**2 < 10**8
    # ALL_ATTACHMENT §6 supplies entropy S <= gb² * M0.
    M0 = Q("1.001") * C * w / weight
    E = sqrt(Q(5, 12) * M0)
    assert E < r / j
    projection = 1 + gb * E * sqrt(2 * j + 4)
    assert projection * M0 < 3 * entrance**2
    # Once the negative mean has been proved, use S <= 1.001 w gb².
    assert projection * Q("1.001") * w < 3 * inner**2
    assert inner < entrance < radius
    assert Q("3.9") * inner**2 > w
    assert Q(7, 35) / inner > Q(".4") / Q(".99")
    assert 1 - Q(".4") * inner > Q(".99")
    print(
        "PASS order",
        n,
        "complex bounds and radius reductions to",
        entrance,
        "then",
        inner,
    )
    print("PASS order", n, "curvature margins and cutoff", seed(n) * (1 - w * gb**2))


if __name__ == "__main__":
    check(4, *map(Q, (".074", ".08", ".0565", ".022")))
    check(6, *map(Q, (".060", ".06", ".0494", ".014")))
