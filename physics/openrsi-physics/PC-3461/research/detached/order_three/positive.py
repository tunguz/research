"""Replay the order-three positive-sign interval cover in positive.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "positive_orders"))
import next_verify
import reversal
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions.")

WIDE = ".03125"
LOW = ".0390625"
HIGH = ".0427648"
FLAGS = (
    "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
)
MODES = {
    "BASE": [],
    "FAST": ["-DPC3461_THREE_FLEX", "-DPC3461_THREE_CENTERED", "-DPC3461_THREE_ACCEL"],
    "CENTER": ["-DPC3461_THREE_FLEX", "-DPC3461_THREE_CENTERED"],
}


MODES["UPPER"] = MODES["FAST"]


def lower(mode):
    return LOW if mode == "UPPER" else WIDE


def acceleration():
    import math

    # Derive the fixed-b coefficients independently from the time field.
    G, A, U, V, b, j, h = sp.symbols("G A U V b j h")
    B = b * b / 2 + 2 - 6 * G
    As = -b * A / 2 + U
    Us = -b * U + G * V
    Vs = 3 * b * V / 2 - 10 * U
    Js = sp.cancel((Vs / U - Us * V / U**2).subs(V, U * j))
    assert sp.expand(Js - (5 * b * j / 2 - 10 - G * j**2)) == 0
    assert sp.cancel(
        (B * j / b + Js).subs(j, h / b)
        - (3 * h - 10 + (2 - (6 + h) * G) * h / b**2)
    ) == 0
    field = sp.Matrix([A, As, Us.subs(V, U * j), Js])
    fixed = B * (field / B).jacobian([G, A, U, j])
    expected = sp.Matrix([
        [6 * A / B, 1, 0, 0],
        [6 * As / B, -b / 2, 1, 0],
        [U * (j - 6 * (b - G * j) / B), 0, -b + G * j, G * U],
        [-j**2 + 6 * Js / B, 0, 0, 5 * b / 2 - 2 * G * j],
    ])
    assert all(sp.cancel(z) == 0 for z in fixed - expected)

    # Inspect the rational table compiled into the solver, including
    # exact dyadic interval endpoints L,H and strict decimal cut tests.
    fragment = (
        (HERE / "positive.cpp")
        .read_text()
        .split("double bounds[][11] = {")[1]
        .split("};")[0]
    )
    rows = [
        tuple(map(Q, line.strip(" {},").split(",")))
        for line in fragment.splitlines()
        if line.strip()
    ]
    assert len(rows) == 9
    for b, g, d, a, plus, L, H, C, cg, ca, cu in rows:
        assert min(b, g, d, a, L, H, C, cg, ca, cu) > 0
        assert 0 <= plus < a and 2 * d <= b * a
        assert all(
            Q(float(x)) == x for x in (b, L, H, (L + H) / 2, (H - L) / 2, cg, ca, cu)
        )
        for x in (g, d, a, plus):
            assert (
                Q(math.nextafter(float(x), -math.inf))
                < x
                < Q(math.nextafter(float(x), math.inf))
            )
        m = g / b**2
        assert min(Q(1, 2), Q(1, 2) + (2 - 6 * g) / b**2) >= 6 / C
        assert L < Q(10, 3) < H and 3 * L - 10 + 2 * L / b**2 < 0
        assert 3 * H - 10 + min(0, (2 - (6 + H) * g) * H / b**2) > 0
        assert m * H < 1 and C >= H
        T = max(5 * H / 2 - 10, 10 - 5 * L / 2 + m * L**2)
        rg = C * plus / b**3 + cg / (ca * b)
        ra = (
            -Q(1, 2)
            + C * ca * max(a / 2, d / b + plus / 2) / (cg * b**2)
            + ca / (cu * b)
        )
        ru = -1 + m * H + cu * d * C / (cg * b**2) + cu * d * g / b
        rj = Q(5, 2) - 2 * m * H - (H**2 + C * T) / (b**3 * cg)
        assert rj > max(rg, ra, ru, 0)
    assert Q(0.667) > Q(2, 3)
    print("PASS nine additional terminal inequalities")


def constants():
    acceleration()
    m = Q(18, 59)
    k = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    assert (1 - 2 * m) / (2 - 2 * m) == Q(23, 82)
    eps = Q(11, 696200)
    assert Q(float(WIDE)) == Q(1, 32) < Q(float(LOW)) == Q(5, 128) < k * (1 - eps)
    assert k / (1 + eps) < Q(float(HIGH)) < k
    assert Q(1, 2) == Q(64, 128)
    assert Q(85, 128) < Q(2, 3) < Q(86, 128)
    # For |r|>=3 the vector field r_s is strictly negative. With pi>3.1415
    # the angle in quarter turns is bounded above by the step increment.
    assert 6 - 2 - Q(9, 2) < 0 and Q(3.2) ** 2 > 10
    assert 2 * Q(1.57) < Q("3.1415")
    # Check the quadrant lookup used both for lower and for upper bounds.
    seq = [
        ("+" if (i + 1) // 2 % 2 == 0 else "-") + ("+" if i // 2 % 2 == 0 else "-")
        for i in range(8)
    ]
    assert seq == ["++", "-+", "--", "+-"] * 2
    # At depth <= 43, g,q start with denominator 256. The initial
    # tilted-coordinate intervals have denominators 64,4,1,2.
    for end, den in ((1, 256), (Q(3, 2), 64), (4, 4), (16, 1), (49, 2)):
        assert end * den * (1 << 43) < (1 << 53)
    x, y, a, b, w, s, t = sp.symbols("g q a b w s t")
    ang = 2 * x * y * (1 - y) * w * w
    gx, gy, gw = [sp.diff(ang, c) for c in (x, y, w)]
    assert (
        sp.expand(
            gx * x * (1 - x) * a
            + gy * y * (1 - y) * b
            - gw * w * ((1 - x) * a + (1 - 2 * y) * b) / 2
        )
        == 0
    )
    assert sp.expand(gx + s * gw - 2 * y * (1 - y) * w * (w + 2 * s * x)) == 0
    assert (
        sp.expand(gy + t * gw - 2 * x * w * ((1 - 2 * y) * w + 2 * t * y * (1 - y)))
        == 0
    )
    assert sp.expand(gw - 4 * x * y * (1 - y) * w) == 0
    G, r, k = sp.symbols("G r k")
    f = r * x - k * G * y
    h = k * x - 3 * r * y / 2
    assert sp.expand(x * h - y * f - k * (x * x + G * y * y) + 5 * r * x * y / 2) == 0
    reversal.constants()
    next_verify.constants()
    # The order-two continuation module imports its own positive.py.
    subprocess.run(
        [
            sys.executable,
            "-B",
            "-c",
            "import continuation; continuation.check_estimates()",
        ],
        cwd=HERE.parent / "order_two",
        check=True,
    )
    print(
        "PASS order three, positive sign, angular overlap and phase bounds", flush=True
    )


def records():
    seen = set()
    rows = []
    depth = leaves = states = hits = 0
    for line in (HERE / "positive.txt").read_text().splitlines():
        mode, label, *parts = line.split()
        assert label == "PASS" and mode in MODES
        i, h, j, r, roots, split, bound, escape, node, cap, hit, level, work = map(
            int, parts
        )
        assert 0 <= i < h <= 64 and 0 <= j < r <= 86
        assert Q(float(lower(mode))) <= Q(5, 128)
        cells = {(a, b) for a in range(i, h) for b in range(j, r)}
        assert not seen.intersection(cells)
        seen.update(cells)
        assert min(split, bound, escape, node, cap, hit, level, work) >= 0
        assert roots == 56 * len(cells)
        assert level <= 43 and roots + split == bound + escape + node + cap + hit
        assert work <= 200 * (roots + 2 * split)
        leaves += roots + split
        hits += hit
        states += work
        depth = max(depth, level)
        rows.append((work, mode, parts))
    assert len(seen) == 64 * 86
    print(
        f"PASS {len(seen)} positive squares, {leaves} leaves, {hits} strict tangents, {states} states, maximum depth {depth}",
        flush=True,
    )
    return rows


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="positive-three-") as folder:
        exes = {}
        for mode in sorted({mode for _, mode, _ in rows}):
            if mode == "UPPER" and "FAST" in exes:
                exes[mode] = exes["FAST"]
                continue
            exe = Path(folder) / mode
            subprocess.run(
                [
                    "clang++",
                    *FLAGS,
                    *MODES[mode],
                    str(HERE / "positive.cpp"),
                    "-o",
                    str(exe),
                ],
                check=True,
            )
            exes[mode] = exe

        def run(row):
            _, mode, parts = row
            fresh = subprocess.check_output(
                [str(exes[mode]), "1", *parts[:4], lower(mode), HIGH], text=True
            )
            if fresh.split() != ["PASS", *parts]:
                raise RuntimeError(
                    f"Changed subdivision on {mode} {parts[:4]}: {fresh}"
                )

        with ThreadPoolExecutor(jobs) as pool:
            pending = [pool.submit(run, row) for row in sorted(rows, reverse=True)]
            for n, task in enumerate(as_completed(pending), 1):
                task.result()
                if n % 16 == 0 or n == len(rows):
                    print(f"Replayed {n}/{len(rows)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--records-only", action="store_true", help="skip the interval integrations"
    )
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    assert 1 <= args.jobs <= 32
    constants()
    rows = records()
    if not args.records_only:
        replay(rows, args.jobs)
