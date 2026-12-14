"""Verify the double-end substitutions, mesh coverage and saved records."""

from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path
from subprocess import run
from sys import executable

import sympy as sp

import ratio_flow as flow
from verify_compact_flow import exp_bounds
from verify_ninth_flow import k, z
from verify_eighth_flow import tangent


def model():
    m, x, S = sp.symbols("m x S", positive=True)
    u, a, b, s0, m0, tau = sp.symbols("u a b s0 m0 tau")
    A = 2 * m**3 * (1 - m)
    td = (1 - 2 * m) ** 2 * (1 - m) / (2 * m**3)
    X2 = x**2 * 2 * m / (1 - m)
    G = (1 - 2 * m) * x * sp.sqrt(S)
    P = (1 - m) ** 2 / x**2
    D = 4 * m**3 * x / sp.sqrt(S)
    assert sp.cancel(P * X2 - 2 * m * (1 - m)) == 0
    assert sp.cancel(G**2 * P - A * td * S) == 0
    assert sp.cancel(2 * G * P * D - k(m)) == 0
    assert sp.cancel(sp.diff(td, m) / td + 4 / (1 - 2 * m) + 1 / (1 - m) + 3 / m) == 0
    assert sp.cancel(24 * k(m) ** 2 / td - 3072 * m**9 * (1 - m) ** 3) == 0
    assert (
        sp.cancel(
            sp.diff(k(m), m) / k(m) * m * (1 - m) * (1 - 2 * m)
            - (3 * m - 1) * (4 * m - 3)
        )
        == 0
    )
    # tau = chi - 1/2 + c. Hold m fixed and take delta S = 1.
    y = u + a * (S - s0) + b * (m - m0)

    def delta(f):
        f = f.subs(x, y)
        return f.diff(S) + (y * tau / S - a) * f.diff(u)

    for F, dlog in [
        (G, tau + sp.Rational(1, 2)),
        (P, -2 * tau),
        (D, tau - sp.Rational(1, 2)),
        (G**2 * P, 1),
        (2 * G * P * D, 0),
    ]:
        assert sp.cancel(S * delta(F) / F.subs(x, y) - dlog) == 0
    print("PASS axis identities and sheared direction including the K constraint")


def scaled_root():
    m, S, y = sp.symbols("m S y", positive=True)
    eta = 1 - 2 * m
    b = eta**2 * (1 - m) ** 2 * S
    q = eta * y
    # The affine equation after multiplication by B.
    F = (1 - eta * y) * ((1 - m) ** 2 * S - eta * y**3) - 2 * m**3 * y**3 / S
    assert (
        sp.cancel(2 * (1 - q) * (b - q**3) - k(m) * q**3 / (2 * b) - 2 * eta**2 * F)
        == 0
    )
    T0 = eta * S * (1 - q) / (eta * S * (1 - q) + 2 * m**3)
    assert sp.cancel(T0 - 1 / (1 + k(m) / (4 * b * (1 - q)))) == 0
    assert (
        sp.expand(
            F.diff(y)
            + eta * (1 - m) ** 2 * S
            + eta * y**2 * (3 - 4 * eta * y)
            + 6 * m**3 * y**2 / S
        )
        == 0
    )
    print("PASS scaled affine equation, derivative and ratio")


def bounds():
    lo, mid, deep, last, end = map(lambda n: Q(n, 1024), (476, 492, 496, 498, 500))

    def td(m):
        return (1 - 2 * m) ** 2 * (1 - m) / (2 * m**3)

    def xd2(m):
        return 2 * m / (1 - m)

    assert (
        lo == Q(119, 256)
        and deep == Q(31, 64)
        and last == Q(249, 512)
        and end == Q(125, 256)
    )
    assert 2 * lo * (1 - lo) > Q(11, 16) ** 2
    assert xd2(end) * Q(7, 16) ** 2 < Q(11, 16) ** 2
    assert xd2(deep) / 4 < Q(11, 16) ** 2
    assert xd2(lo) * Q(19, 16) ** 2 > Q(3, 2) ** 2
    assert 24 * k(mid) ** 2 > Q(1, 512)
    assert k(end) > Q(1, 2**44)
    assert Q.from_float(0.00149999) < Q(3, 2000) <= Q.from_float(0.0015)
    assert Q.from_float(0.001469) < Q(1, 680) < Q.from_float(0.00148) < Q(3, 2000)
    for n, r, jmin, jmax, power in [
        (476, 492, 3, 18, 11),
        (492, 496, 3, 16, 12),
        (496, 498, 5, 13, 13),
        (498, 500, 7, 16, 13),
    ]:
        a, b = Q(n, 1024), Q(r, 1024)
        assert (Q(1, 680) if n >= 496 else 24 * k(a) ** 2) / td(a) > Q(jmin, 8)
        assert 4 / (1 - 2 * a) > 3 * power
        assert 1 / (exp_bounds(power * z(r))[0] * td(b)) < Q(jmax, 8)
    assert exp_bounds(Q(13, 2))[1] < 680
    assert k(end) == Q(100552734375, 2**44)
    assert Q.from_float(0.00078) < 24 * k(end) ** 2
    assert Q.from_float(0.001471) > Q(1, 680)
    assert 24 * k(last) ** 2 / td(last) > Q(4, 8)
    assert Q(1, 680) / td(end) < Q(10, 8)
    assert Q(10, 8) < (last**3 * Q(161, 16)) ** 2
    assert exp_bounds(Q(7))[1] < 1100
    assert 4 * (1 - 2 * end) * 2 < 3
    assert (1 - end) ** 2 < 16 * end**3
    assert (1 - 2 * end) * 2 < 1
    assert Q(3, 4) < 3584 * end**9 * (1 - end) ** 3
    assert 3584 * Q(1, 2) ** 12 == Q(7, 8)
    assert Q(1, 16) < Q(1, 11)
    assert 1 / end**3 < Q(161, 16)
    assert exp_bounds(14 * z(504))[0] > 768
    assert 2 * Q(1, 2) ** 3 * Q(1, 2) == Q(1, 8)
    assert Q(64, 128) == Q(4, 8) and Q(22, 8) == Q(11, 4)
    print("PASS closed intersections, angular endpoints and volume inequalities")
    print(
        "Strip endpoint",
        k(end),
        float(k(end)),
        "percent",
        float(100 * (1 - k(end) / k(Q(1, 3)))),
    )


def grids():
    keys = list(flow.tiles())
    assert len(set(keys)) == len(keys)

    def part(i):
        return {k[1:] for k in keys if k[0] == i}

    assert part(0) == set(product([1], range(103, 118), range(476, 492)))
    assert part(5) == {(1, 112, 494), (1, 112, 495)}
    assert not part(1) & part(5)
    assert (part(1) | part(5)) == set(product([1], range(103, 116), range(492, 496)))
    assert part(6) == set(product([1], range(107, 116), range(498, 500)))
    assert part(7) == set(product([1], range(104, 110), range(498, 500)))
    assert part(8) == set(product([1], range(64)))
    assert part(9) == set(product([1], range(4, 22)))
    assert part(2) == part(4) == set(product([1], range(32)))
    assert part(3) == set(product([1], range(105, 113), range(496, 498)))
    assert part(10) == (
        set(product([1], [106], range(500, 512)))
        | set(product([1], [107], range(500, 512)))
    )
    print("PASS closed grids", len(keys))


def logs():
    path = Path(__file__).with_name("ratio_flow_tiles.txt")
    rows = path.read_text().splitlines()
    flow.audit(rows)
    assert [tuple(map(int, row.split()[:-7])) for row in rows] == list(flow.tiles())
    for bad in (
        rows[:-1],
        rows + [rows[1]],
        [rows[0] + " 0", *rows[1:]],
        [" ".join(rows[0].split()[:-1] + ["99"]), *rows[1:]],
    ):
        try:
            with redirect_stdout(StringIO()):
                flow.audit(bad)
        except ValueError:
            continue
        raise AssertionError("Malformed grid was accepted")
    print("PASS missing, duplicate, malformed, excessive-depth records rejected")
    print(path.name, sha256(path.read_bytes()).hexdigest())
    for i, label in enumerate(flow.LABELS):
        print(label, sha256(flow.source(i).encode()).hexdigest())


def dependencies():
    """Check every new saved flow grid with its own audit, without integration."""
    root = Path(__file__).resolve().parent
    tiles = steps = 0
    for name in (
        "thirteen_small_x",
        "thirteen_x",
        "fourteen_small_x",
        "fourteen_x",
        "jet_768",
        "ratio_flow",
    ):
        path = root / (name + "_tiles.txt")
        if name != "ratio_flow":
            cmd = [executable, "-B", name + ".py", "--audit", path.name]
            run(cmd, cwd=root, check=True, stdout=-1)
        rows = path.read_text().splitlines()
        count = sum(int(row.split()[-5]) for row in rows)
        print("PASS", name, len(rows), count, sha256(path.read_bytes()).hexdigest())
        tiles += len(rows)
        steps += count
    print("Total new flow tiles", tiles, "trial steps", steps)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    model()
    scaled_root()
    tangent()
    bounds()
    grids()
    logs()
    dependencies()
