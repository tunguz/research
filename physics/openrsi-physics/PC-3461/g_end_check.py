"""Check the algebra and numerical margins in G_END.md with exact rationals."""

from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path

import sympy as sp
import g_end
import verify_vertex_flow

r = sp.Rational


def volume_cone():
    # Same coordinates as VERTEX_FLOW. Use the full state block, even
    # though our second entrance test has the sharper bound on J.
    nu = (sp.sqrt(5) - 1) / 2
    q = 3 / (2 * (2 + nu))
    M = sp.Matrix(
        [
            [q, nu, 0, r(1, 4)],
            [r(3, 2), 2 * nu - 1, 1, r(7, 8)],
            [0, 0, 0, 1],
            [-q / (1 + nu), 1, 1, -r(5, 8)],
        ]
    ).applyfunc(sp.radsimp)
    inv = M.inv().applyfunc(lambda e: sp.radsimp(sp.simplify(e)))
    X = sp.symbols("u v w l j")
    j = X[4]
    R, p, L, H = M * sp.Matrix(X[:4]) + sp.Matrix([1, 1, 0, 1])
    Z = (p * p + p * H + H * H) / 3
    f = sp.Matrix(
        [
            r(1, 2) - R**2 + R * p - L / 4 - j / 4 - Z / 2,
            R * p - Z,
            L * H,
            1 - L - R * H + j / 2,
        ]
    )
    nonlinear = (inv * f - sp.diag(nu, -1 - nu, -1, 1) * sp.Matrix(X[:4])).applyfunc(
        sp.expand
    )
    radii = [r(1, 16), r(1, 512), r(1, 512), r(1, 256), r(1, 2048)]
    weights = [1, r(1, 4), r(1, 4), 1, r(1, 64)]

    def mag(y):
        return sum(
            abs(c) * sp.prod(a**k for k, a in zip(m, radii))
            for m, c in sp.Poly(sp.expand(y), *X).terms()
        )

    def diff(y):
        return sum(mag(y.diff(x)) * weight for x, weight in zip(X, weights))

    for expr, maximum in zip(
        [H, p, *nonlinear[:3]], ["1.48", "2.69", ".056", ".061", ".022"]
    ):
        assert diff(expr) < r(maximum)
    assert r(".97") - r("1.48") / 256 > r(".96")
    assert nu + r(".056") < r(".96")
    assert -r("1.87") / 64 + r("4.17") / 65536 < 0
    # Change the time at the exit to remove Delta L for the volume mode.
    lower = (nu * 5 / 128 - r(".0008")) / r("1.03") - r(1, 256)
    assert lower > r(".018")
    for rate, bound in [(1 + nu, ".0012"), (sp.S(1), ".0004")]:
        assert (rate / 512 + r(bound)) / r(".97") + r(1, 1024) < r(".018") * 3 / 8
    assert r("2.13") / 65536 / r(".97") + r(1, 256 * 64) < r(".018") / 64
    assert r(".93") ** 3 / 256 > r(1, 512)
    assert sp.simplify(q + 3 * nu - r(3, 2) * (1 + nu)) == 0
    assert (inv * sp.Matrix([-q, -r(3, 2), 0, -r(3, 2) + 3 * nu])).applyfunc(
        sp.simplify
    ) == sp.Matrix([-1, 0, 0, 0])
    assert all(sum(abs(x) for x in inv.row(i)) < 3 for i in range(4))
    assert r(".006") < r(".994") / 16
    print(
        "PASS invariant volume cone, signed time shift and conversion to the common cone"
    )


def variation():
    """Check the regularized variables and normalized directions algebraically."""
    d, c, z, lam, radius = sp.symbols("d c z lam r")
    F = sp.Matrix([-1, 2, -1])

    def tangent(sigma):
        return sp.Matrix([sigma, 1 - 2 * sigma, sigma - 1])

    assert (tangent(d) + (-c - r(1, 3)) * F - tangent(d + c + r(1, 3))).applyfunc(
        sp.expand
    ) == sp.zeros(3, 1)
    assert (z * tangent(-1 / z) - sp.Matrix([-1, z + 2, -z - 1])).applyfunc(
        sp.expand
    ) == sp.zeros(3, 1)
    P, D = radius * lam, radius * (1 - lam)
    dp, dd = P * (1 - 2 * d), D * (d - 1)
    assert sp.expand((dp + dd) / radius - (-1 + d + (2 - 3 * d) * lam)) == 0
    assert (
        sp.cancel((dp - lam * (dp + dd)) / radius - lam * (1 - lam) * (2 - 3 * d)) == 0
    )

    X, B, Y, L, S, R, C, h = sp.symbols("X B Y L S R C h")
    G = 1 - X
    # S here is the unscaled quantity Lp/sinh(T), h=sinh(T), C=coth(T).
    p = S * h / L
    left = sp.Matrix([X, B, Y, L, S])
    rhs = sp.Matrix(
        [
            G * B,
            X - L / 2 - (C - Y) * B,
            3 * X / 2 - (2 * C - Y) * Y,
            S * h + 3 * B * L,
            -Y * S - 3 * B**2 * L / h,
        ]
    )
    pdot = (sp.Matrix([p]).jacobian(left) * rhs)[0] + p * C
    assert sp.cancel(pdot - ((C - Y) * p - p**2 - 3 * p * B - 3 * B**2)) == 0
    x, b, y, lvar, s = sp.symbols("x b y lvar s")
    V = sp.Matrix([x, b, y, lvar * radius, s * radius])
    target = sp.Matrix(
        [
            G * b - B * x,
            x - radius * lvar / 2 - R * b + B * y,
            3 * x / 2 - 2 * R * y,
            (s * h + 3 * B * lvar) * radius + 3 * b * L,
            (-Y * s - 3 * B**2 * lvar / h) * radius - y * S - 6 * B * b * L / h,
        ]
    )
    assert (rhs.jacobian(left) * V - target.subs(R, C - Y)).applyfunc(
        sp.expand
    ) == sp.zeros(5, 1)
    print("PASS tangent decomposition, scaled axis variables and their variations")


def exponential_upper(q):
    """Upper bound on exp(q), 0<=q<=2, by a geometric bound on the tail."""
    q = Q(q)
    assert 0 <= q <= 2
    return sum(q**j / factorial(j) for j in range(12)) + q**12 / factorial(12) / (
        1 - q / 13
    )


def decay(q):
    """Upper bound on exp(-q) using a lower bound on exp(q)."""
    q = Q(q)
    assert q > 0
    return 1 / sum(q**j / factorial(j) for j in range(201))


def margins():
    # Evaluated at rho=520. All products of rho with a decreasing
    # exponential below decrease for rho >= 520.
    assert exponential_upper(Q(65, 96)) < 2
    assert exponential_upper(Q("1.8")) < 7
    assert decay(2) < Q(3, 22)  # suffices for coth(1)<1.32
    rho = Q(520)
    tau = rho / 8
    eps = decay(rho / 6)
    assert eps < Q(1, 10**37)
    assert Q(".6") / 2 - rho * decay(rho) / (3 * Q(".99")) > Q(1, 4)
    assert Q(".105") * decay(rho / 48) + decay(rho * (Q(11, 16) - Q(1, 6))) < 1
    assert (4 + 2 * tau) * eps < Q(1, 10**25)
    assert 2 * decay(15) < Q(1, 10**6)
    assert 3 * decay(30) < Q(1, 10**10)
    assert 1000 * rho * decay(rho * (Q(3, 4) - Q(1, 6))) < Q(".99")
    assert decay(Q("19.5")) + Q(1, 10**8) < Q(1, 10**6)
    assert 2 * decay(16) + Q(2, 10**6) < Q(1, 10**5)
    assert (10000 * rho + 2) * decay(Q("1.6") * (tau - 36) - 15) + Q(".0002") / Q(
        "1.6"
    ) < Q(".001")
    assert 25000 * rho * decay(3 * rho / 32) < Q(1, 10**10)
    assert 100 * (4 + 11000 * rho) * decay(rho / 8) < Q(1, 10**10)
    print("PASS logarithmic time, derivative margins and weighted remainder")


def audit():
    root = Path(__file__).resolve().parent
    parent = root / "vertex_flow_tiles.txt"
    assert (
        sha256(parent.read_bytes()).hexdigest()
        == "e470107f9820a932059e2ad9047653354877c7def4e41bc5607bc702dfc6f69a"
    )
    rows = [list(map(int, x.split())) for x in parent.read_text().splitlines()]
    exits = {row[1]: row[-4] for row in rows if row[0] == 1}
    assert set(exits) == set(range(-1, 16))
    assert {j for j, v in exits.items() if v} == {2}
    assert set(g_end.tiles()) == {(0, 2, 40, 1023, i) for i in range(16)} | {
        (1, 2, 40, 1023, 0),
        (2, 2),
    }
    print("PASS sole viable original exit panel and new grids")
    p = root / "g_end_tiles.txt"
    g_end.audit(p.read_text().splitlines())
    print("Record", sha256(p.read_bytes()).hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify_vertex_flow.physical()
    verify_vertex_flow.cone()
    volume_cone()
    variation()
    margins()
    audit()
