"""Emit exact polynomial coefficient bounds for local Legendre continuation."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
import zero_attachment as a

if not __debug__:
    raise RuntimeError("Enable assertions")


def root(x):
    assert x >= 0
    n = isqrt((x.numerator << 320) // x.denominator)
    return Q(n + 1, 1 << 160)


def value(v, r):
    if not v:
        return "0"
    t = float(v * root(r))
    u = Q(t)
    assert (
        v * u > 0
        and (1 - Q(1, 2**50)) ** 2 < u * u / (v * v * r) < (1 + Q(1, 2**50)) ** 2
    )
    return t.hex()


def upper(v):
    if v == 0:
        return "0"
    if not isinstance(v, Q):
        v = Q(v)
    t = float(v * (1 + Q(1, 2**48)))
    assert Q(t) >= v > 0
    return t.hex()


def emit(n, path):
    assert 12 <= n <= 32
    m = 2 * n - 3
    b, q = Q(5, 14), Q(9, 14)
    c = n * (n + 1) - 6
    g = c - 6
    k2 = lambda i: factorial(i + 3) // factorial(i - 3)
    kap = root(Q(720, k2(n)))
    sup = root(Q(720 * n * (n + 3), 2 * k2(n)))
    # High F coefficient by paired Dirichlet estimate and Bessel.
    sigma = root((Q(".372") * c / g) ** 2 + 4 * Q(".743") ** 2 * c / g**2) + root(
        sum(
            (6 * b) ** 2 * (2 * i + 1) / (2 * (i * (i + 1) - 12) ** 2)
            for i in range(n, 151)
        )
        + Q(5, 150**2)
    )
    alpha = (c * q + 6 * b) / g
    assert sigma < Q(".55")
    ux, uw = m, m + 1
    mixed = defaultdict(Q)
    coeff = defaultdict(Q)
    ix = lambda i: n + i - 3
    p0 = lambda i, j: a.frac(a.p(i, j)[0])
    with path.open("w") as out:

        def write(*parts):
            print(*parts, file=out)

        write(n, upper(kap), upper(sup), upper(sigma), upper(alpha))
        # x=0 values of E,E',E'',nu,(A nu)'.
        for i in range(n):
            row = [p0(i, j) for j in range(3)] + [a.frac(a.nu(i)[k]) for k in (0, 1)]
            write(*(value(y, Q(2 * i + 1)) for y in row), upper(root(Q(2 * i + 1))))
        # sup norms from Bessel at the central point for the E tail.
        for j in range(3):
            # |p_ij(0)| <= 2. k_ij^2/k_i3^2 <= 1/((i-2)(i+3))^(3-j)
            write(upper(root(Q(2880, (n - 3) ** (5 - 2 * j) * (5 - 2 * j)))))
        for k in range(3, n):
            write(value(6 * p0(k, 3) / (k * (k + 1) - 6), a.scale(k, 3)))
        for j in range(n):
            for k in range(3, n):
                # Bilinear terms in ((1+nu)w)(0), order i>=3.
                total = Q()
                for i in range(3, j + k + 1):
                    if i % 2 == 0:
                        continue
                    v = a.frac(
                        a.mean(a.A**3 * a.p(i, 2) * a.nu(j).derivative() * a.p(k, 3))
                    )
                    e = a.frac(a.mean(a.A**3 * a.p(i, 3) * a.p(j, 0) * a.p(k, 3)))
                    total += (
                        p0(i, 3)
                        * a.scale(i, 3)
                        * (2 * v + 6 * b * e / (i * (i + 1) - 6))
                    )
                write(value(total, a.scale(j, 0) * a.scale(k, 3)))
        for i in range(2, 2 * n - 1):
            # Only tuples with at most one high index matter.
            for j in range(2 * n - 1 if i < n else n):
                for k in range(3, 2 * n - 1 if i < n and j < n else n):
                    if i + j + k < 2 * max(i, j, k) or (i + j + k) % 2:
                        continue
                    f, t, h, sc = a.tensor(i, j, k)
                    f, t, h = map(a.frac, (f, t, h))
                    if i == 3:
                        rr = a.frac(a.mean(a.A**3 * a.p(3, 3) * a.p(j, 0) * a.p(k, 3)))
                        entries = [(0, -h, Q(1)), (ix(3), -b * (rr - h), Q(1))]
                    else:
                        entries = [
                            (
                                i if i < n else ux,
                                t,
                                Q(720, k2(i)) if 4 <= i < n else Q(1),
                            )
                        ]
                        if i > 3:
                            entries.append((ix(i) if i < n else uw, f, Q(1)))
                    for row, v, fac in entries:
                        if not v:
                            continue
                        if max(i, j, k) < n:
                            coeff[row, j, ix(k)] = (v, sc * fac)
                        else:
                            mixed[row, j if j < n else ux, ix(k) if k < n else uw] += (
                                v * v * sc * fac
                            )
        write(len(coeff) + len(mixed))
        for key, (v, sc) in coeff.items():
            write(*key, value(v, sc))
        for key, sq in mixed.items():
            write(*key, upper(root(sq) * (kap if key[1] == ux else 1)))


# Columns (right edge, lower height, upper height) in units of 1/64.
STEPS = [
    (48, 41, 41),
    (60, 39, 40),
    (68, 35, 40),
    (76, 30, 39),
    (80, 22, 38),
    (84, 17, 36),
    (86, 9, 35),
    (88, 6, 33),
    (89, 4, 32),
    (90, 4, 31),
    (91, 4, 30),
    (92, 4, 28),
]


def run(case, jobs):
    quadrant = case == "quadrant"
    degree = 20 if quadrant else 28
    with tempfile.TemporaryDirectory(prefix="pc3461-slopes-") as d:
        dat = Path(d) / "coefficients"
        exe = Path(d) / "local"
        emit(degree, dat)
        if not quadrant:
            with dat.open("a") as out:
                print(".25", file=out)
                for row in STEPS:
                    print(*row, file=out)
        flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
        if quadrant:
            flags.append("-DQUADRANT")
        subprocess.run(
            [
                "clang++",
                *flags,
                f"-DDEG={degree}",
                str(HERE / "local.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        with dat.open("rb") as inp:
            subprocess.run([str(exe), str(jobs)], stdin=inp, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--case", choices=["both", "upper", "quadrant"], default="both")
    args = parser.parse_args()
    assert 1 <= args.jobs <= 12
    for case in ("upper", "quadrant"):
        if args.case in ("both", case):
            run(case, args.jobs)
