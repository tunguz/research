"""Order-three flux cover in row 3, on 1/256 <= K <= 1/128. See highq.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

import sympy as sp

import flux
import middle

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

HERE = Path(__file__).resolve().parent


def checks():
    """Check the section and weighted cone inequalities on binary64 inputs."""
    G, b, j, h, rho = sp.symbols("G b j h rho")
    B = 2 + b**2 / 2 - 6 * G
    jd = -10 + 5 * b * j / 2 - G * j**2
    # Fixed-b identities and the time derivative of each weight.
    assert (
        sp.cancel(
            (B * j + 6 * (-b + G * j)).subs(j, h / b)
            - b * ((Q(1, 2) + 2 / b**2) * h - 6)
        )
        == 0
    )
    assert (
        sp.cancel(
            (-B * j**2 + 6 * jd).subs(j, h / b)
            + (Q(1, 2) + 2 / b**2) * h**2
            - 15 * h
            + 60
        )
        == 0
    )
    for n in (3, 4, 5):
        assert (
            sp.cancel(B * sp.diff(b ** (-n), b) / b + n * (B / b**2) * b ** (-n)) == 0
        )
    # Check the ratio law and its upper barrier at maximal allowed G.
    rate = (B * j / b + jd).subs(j, h / b)
    assert sp.cancel(rate - (3 * h - 10 + h * (2 - (6 + h) * G) / b**2)) == 0
    bound = rate.subs(G, Q(1, 3) + (Q(1, 2) - rho) * b**2 / 6)
    assert (
        sp.cancel(
            bound - (3 * h - 10 - h * ((6 + h) * (Q(1, 2) - rho) / 6 + h / (3 * b**2)))
        )
        == 0
    )
    # The cut-time adjustment is linear in the physical field.
    c, u, v, dc, du, dv, shift = sp.symbols("c u v dc du dv shift")
    adjusted = du + shift * (-b * u - G * v)
    assert (
        sp.expand(
            c * adjusted + dc * u - (c * du + dc * u + shift * (-b * c * u - G * c * v))
        )
        == 0
    )
    # Time-dependent cone powers after clearing u and b denominators.
    dg, da, dU, g, a, d = sp.symbols("dg da dU g a d")
    weight = g / b**3 * dg + a / b**4 * da + d / b**5 * dU
    assert (
        sp.cancel(b**5 * u * weight - u * (g * b * b * dg + a * b * da + d * dU)) == 0
    )
    assert sp.cancel(b**5 * u * (dv + h * du / b) / u - b**4 * (b * dv + h * du)) == 0
    table = (
        (HERE / "highq.hpp").read_text().split("double rows[][9] = {")[1].split("};")[0]
    )
    rows = [
        [Q(float(x)) for x in line.strip(" {},").split(",")]
        for line in table.strip().splitlines()
    ]
    assert len(rows) == 100
    assert tuple(map(Q, flux.NARROW)) == (Q(1, 256), Q(1, 128))
    assert Q(1.64) ** 2 > Q(8, 3)
    assert 1458 * Q(1, 256) > (Q(1, 3) * (6 - Q(2, 3))) ** 3
    gaps = []
    for b, a, d, p, L, H, g, c, u in rows:
        k = Q(8, 25)
        m = 1 / (3 * b * b) + (Q(1, 2) - p) / 6
        assert b >= 1 and 0 < p < Q(1, 2) and min(a, d, g, c, u) > 0
        assert 0 < L < Q(10, 3) < H < 6
        assert all(Q(float(i)) == i for i in ((H + L) / 2, (H - L) / 2))
        assert 3 * L - 10 + 2 * L / b**2 < 0
        assert 3 * H - 10 - H * ((6 + H) * (Q(1, 2) - p) / 6 + H / (3 * b * b)) > 0
        assert 6 * a < p * (1 - 2 * p) * b**3
        assert 2 * d <= a * b
        assert m * H < 1
        assert (Q(1, 2) - p) / 4 < k * k and m * b <= k
        assert (1 + 4 / b**2) * H <= 15
        assert (Q(1, 2) + 2 / b**2) * H - 6 <= 6 - L / 2
        x = Q(5, 2) - 2 * m * H - d * k * u / b**5
        t = max((Q(1, 2) + 2 / b**2) * L**2 + 60 - 15 * L, abs(15 * H - H**2 / 2 - 60))
        gaps.extend(
            [
                x,
                x
                + 3 * p
                - 6 * a / (p * b**3)
                - 6 * (a / 2 + d / b) * c / (p * b**3 * g)
                - d * (6 - L / 2) * u / (p * b**4 * g)
                - t / (p * g),
                x + 4 * p + Q(1, 2) - g / c,
                x + 5 * p + 1 - m * H - c / u,
            ]
        )
    assert min(gaps) > Q(7, 10000)
    print(
        f"PASS {len(rows)} weighted cones, minimum gap {float(min(gaps)):.6g}",
        flush=True,
    )


def source(cone):
    """Refine the grid, adjust numerical choices and optionally add the return bound."""
    text = (HERE / "middle.cpp").read_text()
    updates = [
        (
            "constexpr double lengthFactor = .31, wWeight = 24;",
            "double lengthFactor, wWeight, qWeight; int gd,qd;",
        ),
        ("i < 30;", "i < 40;"),
        ("double h = 1. / 4096;", "double h = 1. / 32768;"),
        ("std::round(x * 2048.) / 2048.", "std::round(x * 65536.) / 65536."),
        ("g1 <= 128", "g1 <= gd"),
        ("q1 <= 128", "q1 <= qd"),
        ("i + .5) / 128, 1. / 256)", "i + .5) / gd, .5 / gd)"),
        ("j + .5) / 128, 1. / 256)", "j + .5) / qd, .5 / qd)"),
        ("bq = a.q.r", "bq = qWeight * a.q.r"),
        (
            "assert(argc == 8);",
            """assert(argc == 13);
  one::gd=atoi(argv[8]);one::qd=atoi(argv[9]);
  one::lengthFactor=atof(argv[10]);one::wWeight=atof(argv[11]);one::qWeight=atof(argv[12]);""",
        ),
    ]
    if cone:
        updates.append(
            (
                '#include "middle_return.hpp"',
                '#include "highq.hpp"\n#include "middle_return.hpp"',
            )
        )
    for old, new in updates:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


def inputs():
    rows = []
    for line in (HERE / "highq.txt").read_text().splitlines():
        mode, j, g, q, h, w, qw, *stats = line.split()
        assert mode in ("edge", "cone")
        j, g, q = map(int, (j, g, q))
        assert g in (4, 8, 16, 32) and q in (4, 8, 16, 32)
        assert 69 <= j <= 108
        assert 0 < Q(float(h)) < Q(37, 100)
        assert 0 < Q(float(qw)) <= 4 and 0 < Q(float(w)) <= 2048
        (
            lo,
            hi,
            left,
            right,
            roots,
            splits,
            bound,
            escape,
            node,
            cap,
            hit,
            depth,
            steps,
        ) = map(int, stats)
        assert (lo, hi, left, right) == (3 * g, 4 * g, j * q, (j + 1) * q)
        assert roots == 56 * g * q
        assert roots + splits == bound + escape + node + cap + hit
        assert min(splits, bound, escape, node, cap, hit, depth, steps) >= 0
        # At maximal tree depth, exact dyadic endpoint precision suffices.
        assert (128 * max(g, q) * 2 ** (depth + 1)).bit_length() <= 53
        assert (49 * 64 * 2**depth).bit_length() <= 53
        assert depth <= 48 and steps <= 200 * (roots + 2 * splits)
        rows.append((steps, mode, j, g, q, h, w, qw, stats))
    return rows


def records():
    checks()
    rows = inputs()
    seen = {(3, j) for _, _, j, *_ in rows}
    assert len(seen) == len(rows) == 32
    assert seen == {(3, j) for j in (*range(69, 74), *range(82, 109))}
    leaves = sum(int(s[4]) + int(s[5]) for *_, s in rows)
    hits = sum(int(s[-3]) for *_, s in rows)
    depth = max(int(s[-2]) for *_, s in rows)
    steps = sum(r[0] for r in rows)
    assert (leaves, hits, steps, depth) == (5743448, 1763232, 829481875, 29)
    print(
        f"PASS {len(rows)} row-three squares, {leaves} leaves, {hits} strict tests, {steps} states, depth {depth}",
        flush=True,
    )
    return seen


def replay(rows, jobs):
    with tempfile.TemporaryDirectory() as tmp:
        for mode in sorted({row[1] for row in rows}):
            exe = Path(tmp) / mode
            subprocess.run(
                [
                    "clang++",
                    *middle.FLAGS,
                    *flux.FLAGS["edge"],
                    "-x",
                    "c++",
                    "-",
                    "-o",
                    exe,
                ],
                input=source(mode == "cone"),
                text=True,
                cwd=HERE,
                check=True,
            )

        def run(row):
            _, mode, j, g, q, h, w, qw, stats = row
            result = subprocess.check_output(
                [
                    Path(tmp) / mode,
                    "1",
                    *stats[:4],
                    *flux.NARROW,
                    str(128 * g),
                    str(128 * q),
                    h,
                    w,
                    qw,
                ],
                text=True,
            )
            if result.split() != ["PASS", *stats]:
                raise ValueError(result)
            print(f"Replayed {mode} square (3,{j})", flush=True)

        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(run, sorted(rows, reverse=True)))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--records-only", action="store_true")
    a = p.parse_args()
    assert 1 <= a.jobs <= 32
    flux.constants()
    records()
    if not a.records_only:
        replay(inputs(), a.jobs)
