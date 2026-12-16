"""Exact local bounds and interval replay for the small-K slope counts."""

import argparse
from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
import re
import subprocess
import tempfile

import sympy as sp

from verify_zero import exp_bounds
from zero_slope_cone import jac

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions")


def constants():
    # Two versions of the degree-22 initial series. Includes the log-scale integral.
    for R, rho, eps, g, a, d, bits in [
        (Q(3, 4), Q(1, 128), Q(1, 32), Q(".55"), 1, 2, 64),
        (Q(11, 10), Q(1, 256), Q(1, 256), Q("1.02"), 7, 52, 32),
    ]:
        if bits == 64:
            assert Q(0.51) + eps < g and Q(0.7) + eps < a and Q(1.8) + eps < d
        else:
            assert Q(1.01) + eps < g and 6 + 20 * eps < a and 51 + 80 * eps < d
        C = 6 * R + 2
        B = 1 / (1 - 2 * C * rho)
        M = (8, 8 * C + 2 * d, 4 * C + 10 * R, 20 + 30 * C * rho)
        F = C + 6 * R
        L = (8, 8 * F + 2 * d, 4 * F + 20 * R, 20 + 30 * F * rho)
        sizes = (R, 8, 2, 10)
        for j, v in enumerate([rho, rho, rho, Q(1, 3)]):
            assert [g, a, 1, 0][j] + v * B * M[j] < sizes[j]
            assert v * (B * L[j] + 12 * R * rho * B * B * M[j]) < sizes[j]
        r = Q(1, 1024) / rho
        assert rho * B * C < 1
        assert 10 * d * r**23 / (1 - r) < Q(1, 2**bits)
    assert 2 * Q(1, 4) ** 15 / factorial(15) < Q(1, 2**65)
    assert exp_bounds(Q(9))[0] > 32 * 129
    assert 6 * Q(8, 7) ** 2 * exp_bounds(Q(30, 64))[1] < 15
    for row in [Q(59, 2), Q(230, 8), Q(542, 20)]:
        assert row < 30
    # Left affine resonance has beta < 4 by the quadratic test.
    x = sp.Symbol("x")
    m = sp.Rational(3, 14)
    warp = m * (1 - x)
    f = (1 - x * x) * (1 - 3 * m + m * x)
    w = 2 - 4 * x + 3 * x * x
    val = sp.integrate(
        f**4 * sp.diff(w, x) ** 2 + (6 - 28 * warp) * f**3 * w**2, (x, -1, 1)
    )
    assert val == -sp.Rational(846112, 108153045)
    print("PASS Cauchy disks, tail bounds, log scale, cap derivative and affine trial")


def position():
    # Polynomial flow in (G,A,r,U,V) with U=QG_xx and V=Q^(3/2)W.
    g, a, r, u, v = sp.symbols("g a r u v")
    flow = [
        a,
        r * a / 2 + u,
        6 * g - 2 - r * r / 2,
        r * u + g * v,
        -10 * u - 3 * r * v / 2,
    ]
    gp = 2 * g * g * (1 - g) + g * (r * a + u) - a * a
    ds = 2 * g * (a + r * u) + g * g * v - a * u
    assert (
        sp.expand(sum(sp.diff(gp, y) * f for y, f in zip([g, a, r, u, v], flow)) - ds)
        == 0
    )
    h, j, k, m, n = sp.symbols("h j k m n")

    def diff(z):
        return sum(sp.diff(z, y) * f for y, f in zip([g, a, r, u, v], [h, j, k, m, n]))

    assert (
        sp.expand(
            diff(gp)
            - (
                (4 * g - 6 * g * g + r * a + u) * h
                + g * (k * a + r * j + m)
                - 2 * a * j
            )
        )
        == 0
    )
    assert (
        sp.expand(
            diff(ds)
            - (
                2 * h * (a + r * u + g * v)
                + 2 * g * (j + k * u + r * m)
                + g * g * n
                - j * u
                - a * m
            )
        )
        == 0
    )
    print("PASS distinguished position and both differentiated polynomials")


def extended():
    src = (HERE / "zero_faces.cpp").read_text()
    for name, bmin, gmin, amax, umax in [
        ("C", Q(9, 4), Q(3, 5), Q(6, 25), Q(9, 50)),
        ("E", Q(5, 2), Q(4, 5), Q(7, 50), Q(1, 10)),
    ]:
        data = src.split("constexpr int " + name + "[6][6] =")[1].split(";")[0]
        flat = list(map(int, re.findall(r"-?\d+", data)))
        assert len(flat) == 36
        c = [flat[6 * j : 6 * j + 6] for j in range(6)]
        assert all(c[i][j] == c[j][i] for i in range(6) for j in range(6))
        assert (
            bmin**2 > 5 and 2 * umax < bmin * amax and 12 * bmin / (bmin * bmin + 4) < 3
        )
        grid = [Q(0)] + [Q(5, 13) + i * (1 / bmin - Q(5, 13)) / 6 for i in range(7)]
        assert grid[-1] == 1 / bmin
        pivots = []
        for l, h in zip(grid, grid[1:]):
            assert l < h
            maxg = min(1, (1 / l**2 + 4) / 12) if l else 1
            assert gmin < maxg
            for g, a, u, v in product(
                [gmin, maxg], [0, amax], [0, umax], [0, 3 * umax]
            ):
                for t, t2 in [(l, l * l), ((l + h) / 2, l * h), (h, h * h)]:
                    mat = [list(row) + [0] for row in jac(t, t2, g, a, u, v)]
                    mat.append([0, 0, -t2, 0, 0, Q(1, 2)])
                    cd = [
                        [sum(a * b for a, b in zip(row, col)) for col in zip(*mat)]
                        for row in c
                    ]
                    m = [
                        [cd[i][j] + cd[j][i] - Q(14, 25) * c[i][j] for j in range(6)]
                        for i in range(6)
                    ]
                    assert all(m[i][j] == m[j][i] for i in range(6) for j in range(6))
                    for i in range(6):
                        pivots.append(m[i][i])
                        assert m[i][i] > 0
                        for j in range(i + 1, 6):
                            for k in range(i + 1, 6):
                                m[j][k] -= m[i][k] * m[i][j] / m[i][i]
        assert len(pivots) == 336 * 6
        print("PASS", name, "336 positive definite rational matrices")


def verify_records():
    next_start = [0] * 3
    total = [0] * 3
    hit = [0] * 3
    rows = []
    for line in (HERE / "zero_faces_replay.txt").read_text().splitlines():
        label, *data = line.split()
        assert label == "PASS"
        face, lo, hi, roots, split, bound, escape, node, cap, tangent, depth = map(
            int, data
        )
        assert face in (0, 1, 2) and min(map(int, data)) >= 0 and depth <= 60
        assert next_start[face] == lo < hi
        next_start[face] = hi
        assert roots == sum(
            38 if face == 0 else 260 if face == 2 and 44 <= j < 58 else 39
            for j in range(lo, hi)
        )
        assert roots + split == bound + escape + node + cap + tangent
        total[face] += roots + split
        hit[face] += tangent
        rows.append(
            ([str(face), str(lo), str(hi), "0", ".125" if face == 2 else "8"], line)
        )
    assert next_start == [64, 64, 86]
    print(
        "PASS A, B, C covers with",
        total,
        "leaves and",
        hit,
        "derivative tests",
        flush=True,
    )
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=12)
    parser.add_argument(
        "--records-only", action="store_true", help="Skip interval recomputation"
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 32
    constants()
    position()
    extended()
    rows = verify_records()
    if args.records_only:
        return
    with tempfile.TemporaryDirectory(prefix="pc3461-small-slopes-") as folder:
        exe = Path(folder) / "faces"
        flags = "-O3 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -pthread".split()
        subprocess.run(
            ["clang++", *flags, str(HERE / "zero_faces.cpp"), "-o", str(exe)],
            check=True,
        )
        for argv, line in rows:
            output = subprocess.check_output(
                [str(exe), *argv, str(args.jobs)], text=True
            ).strip()
            print(output, flush=True)
            if output != line:
                raise RuntimeError("Unexpected subdivision. Inspect this panel.")


if __name__ == "__main__":
    main()
