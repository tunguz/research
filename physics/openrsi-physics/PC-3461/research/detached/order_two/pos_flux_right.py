"""Check the order-two right-end proof in pos_flux_right.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import inf, nextafter
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "positive_orders"))
import positive_end
import verify_negative
import verify_one
import verify_zero_faces


if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def constants():
    verify_one.check_constants()
    verify_zero_faces.constants()
    verify_negative.flux()
    positive_end.identities()
    positive_end.constants()

    # Conversion of strict tests at decimal thresholds.
    for x in (
        ".45",
        ".8",
        ".12",
        "1.4",
        ".35",
        ".54",
        ".26",
        ".16",
        ".40",
        "1.20",
        ".46",
        "2.4",
    ):
        assert Q(nextafter(float(x), -inf)) < Q(x) < Q(nextafter(float(x), inf))
    assert Q(1 / 256) == Q(1, 256)
    assert Q(88, 128) == Q(11, 16) and Q(128, 128) == 1
    assert 8 + 41 <= 52 and 6 + 41 <= 52
    assert Q(".334") < Q(".42")
    assert Q(3.2) ** 2 > 10 and 3**2 > 8
    assert 6 * Q(".46") - 2 - Q("1.2") ** 2 / 2 > 0
    assert 6 * Q(".80") - 2 - Q("2.4") ** 2 / 2 < 0
    assert Q("1.5") ** 2 > 2
    # Completing the square for the possible later value of A.
    A, U, M, x = sp.symbols("A U M x")
    assert (
        sp.cancel(
            (1 + M * x) * (A + U * x)
            - A
            + ((U + M * A) ** 2 - (U + M * A + 2 * M * U * x) ** 2) / (4 * M * U)
        )
        == 0
    )
    m = Q(95, 128)
    assert 6 * m > 4 and 3 * (1 - m) < 2 * m**3

    # Angular velocity of the nonzero divided pair.
    x, y, g, r = sp.symbols("x y g r")
    k = sp.sqrt(10)
    dx = r * x - k * g * y
    dy = k * x - 3 * r * y / 2
    assert sp.expand(x * dy - y * dx - k * (x * x + g * y * y) + 5 * r * x * y / 2) == 0
    # Verify both node formulae and the second derivative for the tube.
    G, A, r, U, V, dG, dA, dr, dU, dV, l = sp.symbols("G A r U V dG dA dr dU dV l")
    c, dc = sp.symbols("c dc")
    z = sp.Matrix([G, A, r, U, V])
    dz = sp.Matrix([dG, dA, dr, dU, dV])
    f = sp.Matrix(
        [
            A,
            c * U + r * A / 2,
            6 * G - 2 - r**2 / 2,
            G * V + r * U,
            -3 * r * V / 2 - 10 * U,
        ]
    )
    w = f.col_join(f.jacobian(z) * dz + f.diff(c) * dc).col_join(sp.Matrix([dr / 2]))
    full = z.col_join(dz).col_join(sp.Matrix([l]))
    t = sp.Matrix(sp.symbols("X:11"))
    X, Y, R, M, N, P, B, S, H, D, L = t
    manual = sp.Matrix(
        [
            Y,
            c * M + (R * A + r * Y) / 2,
            6 * X - r * R,
            X * V + G * N + R * U + r * M,
            -3 * (R * V + r * N) / 2 - 10 * M,
            B,
            c * H + dc * M + (S * A + dr * Y + R * dA + r * B) / 2,
            6 * P - R * dr - r * S,
            P * V + dG * N + X * dV + G * D + S * U + dr * M + R * dU + r * H,
            -3 * (S * V + dr * N + R * dV + r * D) / 2 - 10 * H,
            S / 2,
        ]
    )
    assert (w.jacobian(full) * t - manual).expand() == sp.zeros(11, 1)
    shift = -dV / f[4].subs(V, 0)
    assert shift == dV / (10 * U)
    assert dr + shift * f[2] == dr + shift * (6 * G - 2 - r * r / 2)
    assert sp.cancel(l + shift * r / 2 - l - dV * r / (20 * U)) == 0
    print("PASS right-end mesh, phase, thresholds, warp bounds and node corrections")


def records():
    cells = set()
    rows = []
    leaves = nodes = gates = states = depth = 0
    for line in (HERE / "pos_flux_right.txt").read_text().splitlines():
        label, *numbers = line.split()
        assert label == "PASS"
        g, h, q, r, roots, splits, initial, escape, bad, end, hits, n, steps, cuts = (
            map(int, numbers)
        )
        assert 0 <= g < h <= 88 and 0 <= q < r <= 128
        panel = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert cells.isdisjoint(panel)
        cells.update(panel)
        assert roots == len(panel) * 56
        assert min(splits, initial, escape, bad, end, hits, n, steps, cuts) >= 0
        assert initial + escape + bad + end + hits == roots + splits
        assert cuts <= hits and n <= 41
        gates += cuts
        nodes += hits - cuts
        leaves += roots + splits
        states += steps
        depth = max(depth, n)
        rows.append((numbers[:4], line))
    assert cells == {(i, j) for i in range(88) for j in range(128)}
    assert nodes > 0 and gates == 0
    print(
        f"PASS {len(cells)} negative right squares, {leaves} leaves, {nodes} node signs, {gates} cuts, {states} sampled states, maximum depth {depth}",
        flush=True,
    )
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument(
        "--records-only", action="store_true", help="skip adaptive integration"
    )
    args = parser.parse_args()
    assert args.jobs >= 1
    constants()
    rows = records()
    if args.records_only:
        return
    with tempfile.TemporaryDirectory(prefix="two-right-") as tmp:
        exe = Path(tmp) / "bridge"
        flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
        subprocess.run(
            ["clang++", *flags, str(HERE / "pos_flux_right.cpp"), "-o", str(exe)],
            check=True,
        )

        def replay(row):
            panel, line = row
            result = subprocess.check_output([str(exe), "1", *panel], text=True).strip()
            if result.split() != line.split():
                raise RuntimeError(f"Subdivision changed for {panel}\n{result}\n{line}")
            return result

        with ThreadPoolExecutor(args.jobs) as pool:
            for result in pool.map(
                replay, sorted(rows, key=lambda x: -int(x[1].split()[-2]))
            ):
                print(result, flush=True)


if __name__ == "__main__":
    main()
