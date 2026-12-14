"""Exact checks for DEEP_FLOW.md. This does not redo the integrations."""

from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path

import sympy as sp

import deep_flow
from verify_compact_flow import exp_bounds


def affine():
    g, P, D, m, t, k, r, H, K, b, s = sp.symbols("g P D m t k r H K b s", positive=True)
    A = 2 * m**3 * (1 - m)
    L0 = 2 * (1 - m)
    J0 = 2 * (1 - 2 * m)
    km = A * L0 * J0
    F = 4 * (1 - H) * b * (b - H**3) - K * H**3
    # Implicit differentiation with d(log b) = 1 and dK = 0.
    T = H**3 / b
    chi = (2 - T) / (3 + H * (1 - T) / (1 - H))
    assert (
        sp.cancel(
            (b * F.diff(b) + chi * H * F.diff(H)).subs(
                K, 4 * (1 - H) * b * (b - H**3) / H**3
            )
        )
        == 0
    )
    fk = 4 * (1 - m * k) * (L0 * t - k**3) - L0 * J0 * k**3 / t
    assert sp.cancel(F.subs({b: A * t, K: km, H: m * k}) - A * t * m**3 * fk) == 0
    fb = F.subs({b: g**2 * P, K: 2 * g * P * D})
    assert (
        sp.cancel(fb / (2 * g * P) - (2 * (1 - H) * g * (g**2 * P - H**3) - D * H**3))
        == 0
    )
    pos = 2 * (r - g) * (P * r**3 - g) - D * r
    neg = 2 * (1 - g * r) * (P - g * r**3) - D * r**3
    assert sp.cancel(fb.subs(H, g / r) * r**4 - 2 * g**4 * P * pos) == 0
    assert sp.cancel(fb.subs(H, g * r) - 2 * g**4 * P * neg) == 0
    assert sp.expand(km.diff(m) - 8 * m**2 * (1 - m) * (3 * m - 1) * (4 * m - 3)) == 0
    # The physical tangent, including both terms of the shear.
    y, alpha, beta, g0, D0 = sp.symbols("y alpha beta g0 D0")
    phys = y + alpha * (g - g0) + beta * (D - D0)

    def delta(expr):
        return (
            g * s * expr.diff(g)
            + D * (s - 1) * expr.diff(D)
            + (phys * (1 - 2 * s) - alpha * g * s - beta * D * (s - 1)) * expr.diff(y)
        )

    assert sp.expand(delta(phys) - phys * (1 - 2 * s)) == 0
    assert sp.expand(delta(g**2 * phys) - g**2 * phys) == 0
    assert sp.expand(delta(2 * g * phys * D)) == 0
    assert sp.cancel(delta(-sp.log(phys) / 2) - s + sp.Rational(1, 2)) == 0
    print("PASS affine equations, signs, fixed direction and shear")


def physical_cut():
    G, F, Y, W, Q, Qx = sp.symbols("G F Y W Q Qx")
    L = 2 - 2 * G + (Qx * F + Q * (Y - F**2 / G)) / G
    B = G**3 * L
    dx = sum(
        der * v
        for der, v in zip(
            [B.diff(a) for a in (G, F, Y, Q, Qx)], [F, Y, G * W, Qx, 6 * G - 2]
        )
    )
    form = (
        (4 - 2 * G) * G**2 * F
        + 2 * Qx * G**2 * Y
        + G**3 * Q * W
        + Qx * G * F**2
        - Q * F**3
    )
    assert sp.cancel(dx - form) == 0
    assert sp.cancel(B.subs({Q: 0, Qx: 1}) - G**2 * (F + 2 * G * (1 - G))) == 0
    print("PASS conversion at the first cut")


def regularized():
    # Verify the polynomial flow in NEGATIVE_JETS.md against MIDDLE_FLOW §2.
    R, p, L, H, J = sp.symbols("R p L H J")
    Z = (p * p + p * H + H * H) / 3
    G = (4 - L - J + 4 * R * p - 2 * Z) / 6
    variables = (R, p, L, H, J)
    velocities = (
        sp.Rational(1, 2) - (L + J) / 4 - R**2 + R * p - Z / 2,
        R * p - Z,
        L * H,
        1 - L + J / 2 - R * H,
        -J * (p + H),
    )
    a, W, N = (p - H) / 3, L * p, L * (p - H) / 3
    rhs = (
        (3 * G - 1) / 2 - R**2,
        G * a,
        G - 1 + L / 2 - R * a,
        W - 3 * N,
        R * W - 3 * a * N,
        L * (G - 1 + L / 2) - R * N + a * (W - 3 * N),
    )
    for expr, new in zip((R, G, a, L, W, N), rhs):
        assert (
            sp.expand(
                sum(expr.diff(x) * v for x, v in zip(variables, velocities)) - new
            )
            == 0
        )
    for b in (Q(3, 8), Q(23, 64), Q(11, 32), Q(1, 2)):
        assert 3 * b - 1 > 0
    assert 3 * Q(23, 64) - 1 == Q(5, 64)
    assert Q(1, 4) + Q(1, 16) + 3 * Q(1, 64) == Q(23, 64)
    assert Q(1, 4) + Q(1, 16) + Q(1, 32) == Q(11, 32)
    assert Q(3, 8) > Q(23, 64) > Q(11, 32) > Q(1, 3)
    assert 3 * Q(11, 32) - 1 == Q(1, 32)
    g, ell, E = sp.symbols("g ell E")
    K = 2 * g**3 * ell * (E - ell)
    assert sp.expand(g**3 * E**2 / 2 - K - g**3 * (2 * ell - E) ** 2 / 2) == 0
    assert Q(1, 2**30) ** 2 / 2 == Q(1, 2**61)
    assert Q(1, 2**30) / Q(4, 81) == Q(81, 2**32)
    print("PASS regularized equations, directional powers and small-E cutoff")


def margins():
    zmin = Q(441, 4096) ** 2
    assert 3 * Q(86, 256) - 1 < zmin
    assert Q(1, 31) < 6 * zmin and Q(1, 127) < 5 * zmin
    assert exp_bounds(6 * (3 * Q(115, 256) - 1))[0] > 8
    assert Q(16, 99) > Q(3, 8) ** 2
    assert Q(16, 99) ** 6 > Q(1, 65536)
    assert Q(120, 256) == Q(15, 32)
    assert 6 * (3 * Q(15, 32) - 1) == Q(39, 16)
    assert exp_bounds(Q(39, 16))[1] < 16
    assert exp_bounds(Q(13, 8))[1] < Q(86, 16)
    assert exp_bounds(Q(3))[1] < 64
    assert exp_bounds(Q(1, 2))[1] < 2
    assert Q(32, 729) < Q(".043896")
    assert Q(4, 81) / 64 > Q(".00077") and Q(4, 81) / 65536 > Q(".00000075")
    assert Q(1, 8) / 16 == Q(".0078125") and Q(1, 8) / 8 == Q(".015625")
    assert Q(1, 9) > Q(".11") and Q(4, 9) > Q(".44")
    assert Q(1, 4) * Q(1, 8) < Q(12, 64) ** 2
    assert Q(4, 27) * 2 * 8 < 3
    assert (Q(11, 2) ** 4) / 8**3 < Q(10, 8) ** 4
    assert Q(2401, 16384) ** 6 / 3000000 > Q("3.30e-12")
    print("PASS domain thresholds and rational margins")


def cover():
    jobs = list(deep_flow.tiles())
    assert len(jobs) == len(set(jobs))
    for case in (0, 1, 2):
        group = [(j, n) for c, a, j, n in jobs if c == case and a == 1]
        bands = range(86, 115) if case else range(85, 128)
        assert {n for _, n in group} == set(bands)
        for n in bands:
            ts = []
            for j, k in group:
                if k != n:
                    continue
                if j >= 100:
                    ts.append((Q(j - 100, 32), Q(j - 99, 32)))
                else:
                    h = Q(2) ** (j - 15)
                    ts.append((1 - 4 * h, 1 - 2 * h))
            ts.sort()
            assert ts[0][0] == (Q(1, 8) if case else Q(1, 16))
            assert ts[-1][1] == 1 - (Q(1, 32) if case else Q(1, 128))
            assert all(a[1] == b[0] for a, b in zip(ts, ts[1:]))
    assert {job[1:] for job in jobs if job[0] == 3} == set(
        product(range(22), range(16), range(24))
    )
    assert {job[1:] for job in jobs if job[0] == 4} == set(
        product(range(3, 22), range(12), range(10))
    )
    assert len(jobs) == 1161 + 2 * 667 + 8448 + 2280
    print("PASS full parameter cover", len(jobs), "tiles")


def logs():
    path = Path(__file__).with_name("deep_flow_tiles.txt")
    data = path.read_text().splitlines()
    deep_flow.audit(data)
    # Check rejection of incomplete, duplicated, and corrupted summaries.
    for corrupted in (data[:-1], data + [data[0]], [data[0] + " 0", *data[1:]]):
        try:
            with redirect_stdout(StringIO()):
                deep_flow.audit(corrupted)
        except ValueError:
            continue
        raise AssertionError("Malformed record accepted")
    print("PASS negative tests")
    print(path.name, sha256(path.read_bytes()).hexdigest())
    for i, label in enumerate(deep_flow.LABELS):
        print(label, sha256(deep_flow.source(i).encode()).hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    affine()
    physical_cut()
    regularized()
    margins()
    cover()
    logs()
