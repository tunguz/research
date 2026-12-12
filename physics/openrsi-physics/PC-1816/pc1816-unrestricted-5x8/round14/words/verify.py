#!/usr/bin/env python3
"""Rebuild all-state word boxes and optionally emit their disjoint dyadic coordinates."""
import argparse
from collections import Counter
from fractions import Fraction as F
import gzip
import hashlib
from itertools import product
import json
from math import isqrt
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SCALE = 1 << 24
WIDTH = (F(5, 12), F(1, 3), F(5, 12), F(1))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def check_bank(path):
    """Every initial tile either covers an eighth-grid block or is one of its 16 children."""
    coarse, fine = set(), set()
    with path.open() as src:
        version, nf, nt = src.readline().split()
        require(version == "H51WORDS1", "direction archive version")
        for _ in range(int(nf)):
            require(len(src.readline().split()) == 9, "Hermitian direction length")
        for line in src:
            s, d, *tail = map(int, line.split())
            pos, num, ids = tuple(tail[:4]), tail[4], tail[5:]
            require(
                s in (1, -1)
                and d in (12, 16)
                and all(0 <= x < 2 ** (d // 4) for x in pos)
                and len(set(ids)) == len(ids) == num
                and all(0 <= i < int(nf) for i in ids),
                "invalid initial tile",
            )
            group = coarse if d == 12 else fine
            require((s, pos) not in group, "duplicate initial tile")
            group.add((s, pos))
    parents = Counter((s, tuple(x // 2 for x in pos)) for s, pos in fine)
    require(
        not (set(parents) & coarse)
        and len(parents) + len(coarse) == 2 * 8**4
        and all(c == 16 for c in parents.values())
        and len(coarse) + len(fine) == int(nt),
        "initial tiles must partition both full chart sheets",
    )


# Independent rational rectangular intervals for two matrix-control frames.
def point(x):
    return (x, x)


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x):
    return -x[1], -x[0]


def times(x, y):
    ends = [a * b for a in x for b in y]
    return min(ends), max(ends)


def root(x):
    den = 10**20
    low, high = (isqrt(int(t * den * den)) for t in x)
    return F(low, den), F(high + 1, den)


def cadd(x, y):
    return plus(x[0], y[0]), plus(x[1], y[1])


def cmul(x, y):
    return plus(times(x[0], y[0]), minus(times(x[1], y[1]))), plus(
        times(x[0], y[1]), times(x[1], y[0])
    )


def conj(x):
    return x[0], minus(x[1])


def real(x):
    return point(x), point(F(0))


def control_frame(sign, k):
    t = [w * F(i, 32) for w, i in zip(WIDTH, (13, 15, 3, 21))]
    (a, A), (b, B), (c, C), (d, e) = [
        ((1 - x * x) / (1 + x * x), 2 * x / (1 + x * x)) for x in t
    ]
    phase = point(sign * d), point(e)

    def mix(x, y):
        return cadd(cmul(real(x), phase), real(y))

    U = [
        [mix(-c * A, -C * B * a), mix(c * a, -C * B * A), real(C * b)],
        [real(b * a), real(b * A), real(B)],
        [mix(C * A, -c * B * a), mix(-C * a, -c * B * A), real(c * b)],
    ]
    cosine = times(plus(root(point(F(5))), point(-1)), point(F(1, 4)))
    sine = root(plus(point(1), minus(times(cosine, cosine))))
    roots = [real(F(1))]
    for _ in range(4):
        roots.append(cmul(roots[-1], (cosine, sine)))
    return [[cmul(roots[(i * k) % 5], U[i][j]) for i in range(3)] for j in range(3)]


def control_checks(exe):
    lines = list(
        subprocess.check_output([str(exe), "--controls"], text=True).splitlines()
    )
    require(len(lines) == 30, "missing controls")
    h = [
        [(-10, 0), (4, 7), (-3, 4)],
        [(4, -7), (11, 0), (-6, -3)],
        [(-3, -4), (-6, 3), (5, 0)],
    ]
    for line in lines:
        sign, index, bound, error, *center = map(int, line.split())
        k, j = divmod(index, 3)
        basis = control_frame(sign, k)
        v = basis[j]

        def expectation(u, w):
            q = real(F(0))
            for i, l in product(range(3), repeat=2):
                coef = tuple(map(point, h[i][l]))
                q = cadd(q, cmul(conj(u[i]), cmul(coef, w[l])))
            return q

        proj = [cmul(x, conj(x))[0] for x in v]
        for i, l in ((0, 1), (0, 2), (1, 2)):
            proj.extend(cmul(v[i], conj(v[l])))
        require(
            all(
                c - error <= lo * SCALE <= hi * SCALE <= c + error
                for c, (lo, hi) in zip(center, proj)
            ),
            "native projectors miss a rational reference enclosure",
        )
        # Compute the entire compression in the two other columns. This does
        # not use the adjugate formula implemented by the native verifier.
        u, w = (basis[(j + a) % 3] for a in (1, 2))
        a, b = plus(expectation(u, u)[0], point(-bound)), plus(
            expectation(w, w)[0], point(-bound)
        )
        x, y = expectation(u, w)
        det = plus(times(a, b), minus(plus(times(x, x), times(y, y))))
        require(
            min(a[0], b[0], det[0]) >= 0,
            "native lower eigenvalue fails direct plane test",
        )


def viable_controls(cells, depth):
    """A closed W-empty cell cannot contain any exact viable chart input."""
    path = HERE.parents[1] / "round13/order5_h51/points/inputs.json"
    points = [
        r["unitary"]
        for r in json.loads(path.read_text())
        if r["unitary"]["kind"] == "ckm"
    ]
    require(len(points) == 98, "rational scan input inventory")
    prohibited = set()
    for row in points:
        t = list(map(F, row["half_angle_fractions"]))
        signs = (1, -1) if t[3] == 1 else (row["sc"],)
        for d in range(12, depth + 1):
            indices = []
            for i, x in enumerate(t):
                n = 1 << ((d + 3 - i) // 4)
                scaled = x * n / WIDTH[i]
                z = scaled.numerator // scaled.denominator
                values = [z] if scaled.denominator != 1 else [z - 1, z]
                indices.append([v for v in values if 0 <= v < n])
            for sign, pos in product(signs, product(*indices)):
                prohibited.add((" ".join(map(str, (sign, d, *pos))) + "\n").encode())
    with cells.open("rb") as src:
        require(
            not any(line in prohibited for line in src),
            "certified viable point lies in a W-empty box",
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--emit", type=Path, help="save sign depth i0 i1 i2 i3 for every certified box"
    )
    parser.add_argument(
        "--depth", type=int, help="override the archived depth, between 16 and 28"
    )
    parser.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1))
    args = parser.parse_args()
    receipt = json.loads((HERE / "receipt.json").read_text())
    depth = receipt["depth"] if args.depth is None else args.depth
    require(16 <= depth <= 28 and 1 <= args.jobs <= 64, "depth/worker range")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        bank, exe, cells = (
            folder / "directions.txt",
            folder / "word_bounds",
            folder / "cells.txt",
        )
        with gzip.open(HERE / "directions.txt.gz", "rb") as src, bank.open("wb") as out:
            shutil.copyfileobj(src, out)
        check_bank(bank)
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                "-pthread",
                str(HERE / "word_bounds.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        control_checks(exe)
        result = subprocess.check_output(
            [str(exe), str(bank), str(cells), str(depth), str(args.jobs)], text=True
        )
        viable_controls(cells, depth)
        if depth == receipt["depth"]:
            digest = hashlib.sha256()
            with cells.open("rb") as src:
                for block in iter(lambda: src.read(1 << 20), b""):
                    digest.update(block)
            require(
                result.strip() == receipt["native_result"]
                and digest.hexdigest() == receipt["cells_sha256"],
                "word partition differs from receipt",
            )
        if args.emit:
            shutil.copyfile(cells, args.emit)
        print(result.strip())
        print("Two sheets, 98 viable scan controls and 30 full-plane controls passed.")


if __name__ == "__main__":
    main()
