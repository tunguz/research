"""Reproduce the separate 14z result in THIRTEEN_SMALL_X.md, section 5."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import thirteen_small_x as previous
from middle_flow import compile_cpp
from ten_band import A, K
from thirteen_small_x import exp_bounds

VARIANTS = ("long", "med", "short")


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    a = Q(500, 1024)
    assert a == Q(".48828125") and K(a) < Q(".005719")
    assert exp_bounds(Q(7, 2))[1] ** 2 < 1100
    assert Q(".000911") < 1 / exp_bounds(Q(7, 2))[1] ** 2
    assert Q(".000911") < Q(1, 680)
    assert exp_bounds(7 * (3 * a - 1))[1] ** 2 < 680
    assert 1 / exp_bounds(13 * (3 * a - 1) / 2)[0] ** 2 < Q(".002379")
    assert Q(3, 4) ** 2 * Q(".00238") < Q(3, 64) ** 2
    assert (Q(3, 4) * (1 - 2 * a)) ** 2 < Q(5, 8) ** 2 * Q(".00091")
    print("PASS exact 14z jet bounds", flush=True)


def tiles():
    rows = set()
    for n in range(500, 512):
        left, right = Q(n, 1024), Q(n + 1, 1024)
        low = A(left) * min(Q(1, 680), 1 / exp_bounds(14 * (3 * right - 1) / 2)[1] ** 2)
        high = A(right) / exp_bounds(13 * (3 * left - 1) / 2)[0] ** 2
        assert Q(".000101") < low < high < Q(".000299")
        low_k, high_k = K(right), K(left)
        for a in range(1, 22):
            p, P = max(Q(a, 8), Q(2, 9)), Q(a + 1, 8)
            for i in range(3):
                g, G = Q(i, 64), Q(i + 1, 64)
                if g * g * p > high or G * G * P < low:
                    continue
                for j in range(5):
                    d, D = Q(j, 8), Q(j + 1, 8)
                    if 2 * g * p * d > high_k or 2 * G * P * D < low_k:
                        continue
                    if (
                        4 * p * low * d * d > high_k**2
                        or 4 * P * high * D * D < low_k**2
                    ):
                        continue
                    rows.add((a, i, j))
    assert len(rows) == 68
    return sorted(rows)


def source(variant):
    if variant not in VARIANTS:
        raise ValueError(variant)
    long_step = variant == "long"
    s = previous.source("end", long_step)
    expected = (
        "ae7efc6cf9db902b3ce9b466b011669063fd3b2a5b5507cc7a59a0d9d5cdd6a5"
        if long_step
        else "3363063673a46494fe379ad4aa0996d9658e152b2c3b4ec40e677802b6e48ce7"
    )
    if sha256(s.encode()).hexdigest() != expected:
        raise ValueError("Review the upstream end solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    sub("K.lo()>.00756", "K.lo()>.00572")
    sub(
        "(G*G*P).lo()>.00055 || (G*G*P).hi()<.00017",
        "(G*G*P).lo()>.00030 || (G*G*P).hi()<.00010",
    )
    sub("double l=.484375,r=.5;", "double l=.48828125,r=.5;")
    sub("t.lo()>.00436 || t.hi()<.0015", "t.lo()>.00238 || t.hi()<.00091")
    sub(
        "(V-13*z).lo()>0 || (V-12*z).hi()<0",
        "((V-14*z).lo()>0 && (680*t).hi()<1) || (V-13*z).hi()<0",
    )
    if variant == "med":
        sub("start(j, t, 24, .25, sh)", "start(j, t, 24, .3125, sh)")
    return s


def solver(key):
    a = key[0]
    return "long" if a <= 9 else "med" if a <= 14 else "short"


def audit(lines):
    expected = set(tiles())
    totals = [0] * 7
    deepest = 0
    for line in lines:
        status, *fields = line.split()
        *key, nodes, germs, work, good, drops, cuts, depth = map(int, fields)
        if status != "PASS" or tuple(key) not in expected:
            raise ValueError(line)
        expected.remove(tuple(key))
        counts = (1, nodes, germs, work, good, drops, cuts)
        if (
            min(counts) < 0
            or not 0 <= depth <= 55
            or nodes != 2 * (good + drops + cuts) - 1
            or not good + drops <= germs <= nodes - cuts
        ):
            raise ValueError(line)
        totals = [x + y for x, y in zip(totals, counts)]
        deepest = max(deepest, depth)
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    print("Tiles, nodes, axis attempts, steps, tangent tests, exclusions, cuts, depth")
    print("PASS 14z", *totals, deepest)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=5)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--source", type=Path)
    args = p.parse_args()
    margins()
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines())
        return
    with TemporaryDirectory(prefix="pc3461-fourteen-") as temp:
        folder = Path(temp)
        if args.source:
            args.source.mkdir()
        for name in VARIANTS:
            cpp = (args.source or folder) / (name + ".cpp")
            cpp.write_text(source(name))
            if not args.source:
                compile_cpp(cpp, folder / name)
        if args.source:
            return

        def attempt(key):
            proc = run([folder / solver(key), *map(str, key)], text=True, stdout=-1)
            if proc.returncode or proc.stdout.split()[:4] != ["PASS", *map(str, key)]:
                raise RuntimeError(f"Unresolved {key}\n{proc.stdout}")
            return proc.stdout.strip()

        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(attempt, tiles()))
        audit(lines)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
