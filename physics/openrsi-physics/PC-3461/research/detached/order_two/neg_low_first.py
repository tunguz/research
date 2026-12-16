"""Check the right-hand first-node comparison in neg_low_first.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import inf, nextafter
from pathlib import Path
import subprocess
import tempfile
import sympy as sp
import bridge
import neg_high_drop

HERE = Path(__file__).resolve().parent
DIRECT = "neg_low_first"
DROP = DIRECT + "_drop"
FLAGS = (
    "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
)

if not __debug__:
    raise RuntimeError("Run the comparison checks with assertions enabled")


def constants():
    bridge.constants()
    neg_high_drop.check()
    for digit in [".82", "1.88", "2.35", "2.83", ".164", "1.1"]:
        a = float(digit)
        assert Q(nextafter(a, -inf)) < Q(digit) < Q(nextafter(a, inf))
    assert Q(3.14) < Q(3141, 1000)
    assert 6 * Q(".82") - 4 > 0
    g0 = Q(7, 8)
    t0 = Q(15, 16)
    assert Q(120, 128) == t0
    assert 12 * g0 - 4 == Q(13, 2)
    assert 19**2 < Q(15, 2) ** 2 * Q(13, 2)
    assert 2 * g0 * (1 - g0) == Q(".21875")
    assert 1 / (8 * g0**2) < Q(".164") < Q(3, 16)
    assert (2 * g0 * (1 - g0)) ** 2 / Q(13, 8) < Q(3, 16) ** 2
    for lo, hi in [(t0, Q(19, 20)), (Q(19, 20), Q(1))]:
        d = (lo - g0) / (2 * lo * (1 - lo))
        assert d >= Q(8, 15)
        assert 6 * hi + Q(5, 4) + 1 / (d + Q(13, 8) * d * d) < 8
    t = Q(8, 31)
    assert t * Q(5, 4) ** 2 > Q(5, 8) ** 2
    assert t * (2 * g0 - 1 / (8 * g0**3)) ** 2 > Q(3, 4) ** 2
    assert Q(5, 2) ** 2 < Q(13, 2) < 8 < Q(23, 8) ** 2
    assert (Q(23, 8) - Q(3, 4)) < Q(9, 4)
    assert Q(8, 4) - Q(5, 4) < Q("1.1")
    high = Q(47, 8)
    assert 10 - 3 * high + ((6 + high) * g0 - 2) * high / (12 * g0 - 4) < 0
    low = Q(10, 3)
    assert ((6 + low) * g0 - 2) * low > 20
    r, g, A, P, z, U, V, h = sp.symbols("r G A P z U V h")
    rs = 6 * g - 2 - r**2 / 2
    us = g * V + r * U
    vs = -3 * r * V / 2 - 10 * U
    ratio = -r * V / U
    hs = rs * sp.diff(ratio, r) + us * sp.diff(ratio, U) + vs * sp.diff(ratio, V)
    assert (
        sp.cancel(
            hs.subs(V, -h * U / r) / r - 10 + 3 * h - ((6 + h) * g - 2) * h / r**2
        )
        == 0
    )
    assert (
        sp.cancel(
            sp.diff(((6 + high) * g - 2) / (12 * g - 4), g)
            + 4 * high / (12 * g - 4) ** 2
        )
        == 0
    )
    H = g * (2 * g * (1 - g) + r * A + U) - A * A
    S = 2 * g * (A + r * U) + g * g * V - A * U
    assert sp.cancel(H.subs(U, P - 2 * g * (1 - g) - r * A + A * A / g) - g * P) == 0
    assert (
        sp.cancel(S.subs(V, (P * z - 2 * (A + r * U) + A * U / g) / g) - g * P * z) == 0
    )
    assert Q(43, 16) ** 2 == Q(1849, 256)
    assert Q(3, 4) < Q(7, 8) ** 2
    a, t = sp.symbols("a t")
    E = r * (a + z) - a**2 + a * z - z**2
    assert (
        sp.expand(
            E.subs(z, (r + a) / 2 + t) - r**2 / 4 - 3 * r * a / 2 + 3 * a**2 / 4 + t**2
        )
        == 0
    )
    w = sp.symbols("w")
    f = low + 5 / w
    expression = sp.cancel(
        (10 - 3 * f) * (w + 3) * w**2
        + ((6 + f) * g - 2) * f * w**2
        + 10 * (w + 3) * (6 * g - 2 - (w + 3) / 2)
    )
    poly = sp.Poly(expression, w)
    assert poly.degree() == 2
    for c in poly.all_coeffs():
        assert sp.degree(c, g) == 1 and c.subs(g, g0) > 0 and sp.diff(c, g) > 0
    assert 6 + 2 * high - 2 < 3 * Q(13, 2)
    print("PASS first node, phase, slope and 7/8 section inequalities")


def records():
    jobs = []
    leaves = cuts = states = depth = 0
    seen = set()
    for row in (HERE / (DIRECT + ".txt")).read_text().splitlines():
        label, *data = row.split()
        i, h, j, k, roots, splits, b, e, n, d, f, m, t, c = map(int, data)
        assert label == "PASS" and min(map(int, data)) >= 0
        assert 0 <= i < h <= 123 and 0 <= j < k <= 128
        panel = {(u, v) for u in range(i, h) for v in range(j, k)}
        assert seen.isdisjoint(panel)
        seen.update(panel)
        assert roots == (h - i) * (k - j) * 56 and roots + splits == b + e + n + d + f
        assert c == f and m <= 55 and t <= 200 * (roots + 2 * splits)
        leaves += roots + splits
        cuts += c
        states += t
        depth = max(depth, m)
        jobs.append((DIRECT, ["1", *data[:4]], row))
    assert seen == {(u, v) for u in range(123) for v in range(128)} and cuts > 0
    print(
        f"PASS {len(seen)} right squares, {leaves} leaves, {cuts} cuts, {states} sampled states, depth {depth}"
    )

    rows = iter((HERE / (DROP + ".txt")).read_text().splitlines())
    depth = leaves = states = 0
    for i in range(40, 43):
        for lo, hi in [(0, 5), (5, 12)] if i < 42 else [(0, 5), (5, 6), (6, 12)]:
            panel = []
            previous = [0] * 6
            m = 0
            for j in range(lo, hi):
                row = next(rows)
                label, *data = row.split()
                u, v, y, *c = map(int, data)
                assert (
                    label == "PASS"
                    and (u, v) == (i, j)
                    and m <= y <= 54
                    and len(c) == 6
                )
                m = y
                delta = [a - b for a, b in zip(c, previous)]
                assert min(delta) >= 0 and sum(delta[1:5]) == delta[0] + 1
                assert delta[-1] <= 120 * (2 * delta[0] + 1)
                panel.append(row)
                previous = c
            depth = max(depth, m)
            leaves += previous[0] + hi - lo
            states += previous[-1]
            jobs.append((DROP, list(map(str, (i, i + 1, lo, hi))), "\n".join(panel)))
    assert not list(rows)
    print(
        f"PASS 36 section boxes, {leaves} leaves, {states} sampled states, depth {depth}"
    )
    return jobs


def replay(rows, workers):
    with tempfile.TemporaryDirectory(prefix="first-node-") as tmp:
        for kind in (DIRECT, DROP):
            subprocess.run(
                [
                    "clang++",
                    *FLAGS,
                    str(HERE / (kind + ".cpp")),
                    "-o",
                    str(Path(tmp) / kind),
                ],
                check=True,
            )

        def one(entry):
            kind, args, expected = entry
            actual = subprocess.check_output([str(Path(tmp) / kind), *args], text=True)
            if actual.split() != expected.split():
                raise RuntimeError(f"Different tree from {kind} with arguments {args}")
            print("PASS", kind, *args, flush=True)

        with ThreadPoolExecutor(workers) as pool:
            list(pool.map(one, reversed(rows)))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument(
        "--records-only", action="store_true", help="skip the interval integrations"
    )
    args = p.parse_args()
    assert 1 <= args.jobs <= 40
    constants()
    rows = records()
    if not args.records_only:
        replay(rows, args.jobs)
