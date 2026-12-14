"""Check VOLUME_CUT.md algebra, grids and saved counts without reintegration."""

from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp

import volume_cut as vc
from verify_compact_flow import exp_bounds
from verify_deep_flow import affine, physical_cut, regularized


def volume():
    m, L, J, G, R, p, H, u = sp.symbols("m L J G R p H u", positive=True)
    L0, J0 = 2 - 2 * m, 2 - 4 * m
    F = (
        6 * m * sp.exp(u / 3) * (L0 / L) ** sp.Rational(1, 3)
        + L
        + J0 * L0 * sp.exp(-u) / L
        - 4
    )
    for i in range(2):
        assert sp.simplify(F.diff(L, i).subs({u: 0, L: L0})) == 0
    assert (
        sp.simplify(
            F.diff(L, 2).subs(u, 0) / 2
            - (4 * m * (L0 / L) ** sp.Rational(1, 3) / (3 * L**2) + J0 * L0 / L**3)
        )
        == 0
    )
    constraint = 4 - L - J + 4 * R * p - 2 * (p * p + p * H + H * H) / 3
    assert (
        sp.expand(
            p * (4 * R - 2 * (p + H) / 3) - (constraint + L + J - 4 + 2 * H**2 / 3)
        )
        == 0
    )
    # Projection identity with the shared third input.
    y, q, a, b, s, w, t = sp.symbols("y q a b s w t")
    assert (
        sp.expand(y + w * (q + b * t - q) + (a + s - w * b) * t - (y + (a + s) * t))
        == 0
    )
    print("PASS volume constraint, Taylor coefficients and conditional projection")


def signs():
    A, g, P, D, x = sp.symbols("A g P D x", positive=True)
    t = g**2 * P / A
    K = 2 * g * P * D
    assert sp.cancel(K**2 / t - 4 * A * P * D**2) == 0
    r = t ** sp.Rational(1, 4)
    assert sp.simplify((P * r**3 / g) ** 4 - P**7 * g**2 / A**3) == 0
    assert sp.simplify((g / r) ** 4 - g**2 * A / P) == 0
    # x=t^(1/32), test both directions of the negative comparison.
    for j in (8, 10, 11):
        T = x**32
        R = x**j
        poly = 2 * (1 - g * R) * (A * T / g**2 - g * R**3) - D * R**3
        assert (
            sp.expand(
                poly * g**2 / R**3
                - (2 * (1 - g * R) * (A * x ** (32 - 3 * j) - g**3) - D * g**2)
            )
            == 0
        )
    assert 32 - 3 * 10 == 2 and 32 - 3 * 8 == 8 and 3 * 11 - 32 == 1
    assert Q(11, 32) - Q(1, 3) == Q(1, 96)
    assert Q(1, 2) ** 96 * 2**20 < Q(10, 16) ** 96
    assert Q(1, 2) ** 96 * 2**48 < Q(12, 16) ** 96
    # Use (6) after taking squares, and t=x^32.
    S = 2 * g + D / (1 - g * x**10)
    target = (2 * A * D * x / g) ** 2 - 2 * A * D**2 * S
    assert sp.cancel(target - 2 * A * D**2 / g**2 * (2 * A * x**2 - g**2 * S)) == 0
    assert 48 * Q(5, 16) > 6
    assert 4**2 * (2 + 4 * Q(64, 63)) / 4 < 25
    assert 25 * Q(1, 2) ** 93 < Q(1, 2) ** 88
    print("PASS sign tests, upper jet and small-volume cutoffs")


def bounds():
    z0 = Q(2401, 16384) ** 2
    assert z0 > 3 * Q(87, 256) - 1
    assert exp_bounds(6 * z0)[0] > Q(16, 15)
    assert exp_bounds(Q(7, 2))[1] < 64
    assert 7 * (3 * Q(112, 256) - 1) == Q(35, 16)
    assert exp_bounds(Q(35, 16))[1] < Q(32, 3)
    assert exp_bounds(7 * (3 * Q(120, 256) - 1))[0] > 8
    assert 8**101 < Q(70, 16) ** 192
    assert Q(16, 99) > Q(6, 16) ** 2
    assert Q(16, 99) ** 6 > Q(1, 2**16)
    assert Q(4, 9) / Q(3, 2) ** 2 == Q(16, 81) > Q(".19")
    assert Q(3, 4) ** 2 * Q(3, 32) < Q(1, 4) ** 2
    assert Q(4, 27) * Q(3, 2) * 8 < 3
    assert Q(1, 4) * Q(1, 8) < Q(12, 64) ** 2
    assert Q(11, 2) ** 4 / 8**3 < Q(10, 8) ** 4
    for lo, hi, bmin, bmax in [
        (Q(1, 64), Q(3, 32), Q(".00077"), Q(".01171875")),
        (Q(1, 65536), Q(1, 16), Q(".00000075"), Q(".015625")),
        (Q(1, 16), Q(1, 8), Q(".003"), Q(".015625")),
    ]:
        assert Q(4, 81) * lo > bmin and hi / 8 <= bmax
    assert Q(4, 81) * Q(1, 2**20) / Q(5, 8) ** 3 > Q(1, 2**23)
    assert Q(4, 81) / 16 > Q(1, 2**9)
    for g, P, D, e in [
        (Q(1, 4), Q(1, 4), 1, 8),
        (Q(1, 8), Q(1, 4), 2, 32),
        (Q(1, 8), Q(1, 2), 2, 32),
    ]:
        assert (P + D) / g < e
    assert Q(169, 1024) ** 4 / 10**6 > Q("7.419e-10")
    print("PASS grid margins and uniform quadratic threshold")


def grids():
    jobs = list(vc.tiles())
    assert len(jobs) == len(set(jobs))
    parts = [{k[1:] for k in jobs if k[0] == i} for i in range(len(vc.LABELS))]
    for i, stop, start in [(0, 128, 3), (1, 120, 4)]:
        assert {n for a, j, n in parts[i]} == set(range(87, stop))
        assert all(a == 1 for a, j, n in parts[i])
        for n in range(87, stop):
            ts = []
            for a, j, k in parts[i]:
                if n != k:
                    continue
                if j >= 100:
                    ts.append((Q(j - 100, 32), Q(j - 99, 32)))
                else:
                    h = Q(2) ** (j - 15)
                    ts.append((1 - 4 * h, 1 - 2 * h))
            ts.sort()
            assert ts[0][0] == Q(start, 32) and ts[-1][1] == Q(15, 16)
            assert all(v[1] == w[0] for v, w in zip(ts, ts[1:]))
    for i in (3, 6, 10, 12):
        assert parts[i] == set(product([1], range(16)))
    assert parts[5] == set(product(range(22), range(16), range(24)))
    assert parts[7] == set(product(range(3, 22), range(12), range(10)))
    missing = parts[7] - parts[2]
    assert parts[2] < parts[7] and missing == {(n, 0, 0) for n in (18, 19, 20)}
    assert parts[13] == {
        (4 * n + r, 4 * i + s, j)
        for n, i, j in missing
        for r, s in product(range(4), repeat=2)
    }
    for part, n0, n1, i0, i1 in (
        (4, 4, 16, -8, 3),
        (8, 2, 10, -9, 5),
        (9, 4, 10, -23, -8),
        (11, 2, 12, -25, 5),
    ):
        expected = set(product(range(n0, n1), range(i0, i1), range(4)))
        if part == 8:
            expected.remove((5, 0, 0))
            assert parts[14] == set(product(range(40, 48), range(8), range(4)))
            assert 40 * Q(1, 128) == Q(5, 16) and 48 * Q(1, 128) == Q(6, 16)
            assert 4 * Q(1, 8) == Q(1, 2) and 1 + 8 * Q(1, 8) == 2
        assert parts[part] == expected
    assert len(jobs) == sum(map(len, parts))
    print("PASS grid coverage", len(jobs), "tiles")


def logs():
    path = Path(__file__).with_name("volume_cut_tiles.txt")
    rows = path.read_text().splitlines()
    vc.audit(rows)
    for bad in (
        rows[:-1],
        rows + [rows[0]],
        ["0", *rows[1:]],
        [rows[0] + " 0", *rows[1:]],
    ):
        try:
            with redirect_stdout(StringIO()):
                vc.audit(bad)
        except ValueError:
            continue
        raise AssertionError("Malformed log accepted")
    print("PASS missing, duplicate and corrupted record tests")
    print(path.name, sha256(path.read_bytes()).hexdigest())
    with TemporaryDirectory() as d:
        for i, label in enumerate(vc.LABELS):
            print(label, sha256(vc.source(i, Path(d)).encode()).hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    affine()
    physical_cut()
    regularized()
    volume()
    signs()
    bounds()
    grids()
    logs()
