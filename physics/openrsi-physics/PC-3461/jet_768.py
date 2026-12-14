"""Replay the separate 1/768 jet extension in THIRTEEN_SMALL_X.md, section 6."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import fourteen_small_x as previous
from fourteen_small_x import VARIANTS, solver
from middle_flow import compile_cpp
from ten_band import A, K
from thirteen_small_x import exp_bounds

DIGESTS = {
    "long": "61ddfc082c5d020a17db9d20a5783407d1ed97ebed5d83e9a3ad4b8911d0618f",
    "med": "bdcc0e0d65426dafff3c4de998f3d698a03ff0c6dd5fafd00895b460af6301c7",
    "short": "b24d5e1725160a3e8885c4d91aa20482e0e669a6535138e3722addb8883486f0",
}


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    a, b = Q(500, 1024), Q(504, 1024)
    assert a == Q(".48828125") and b == Q(".4921875")
    assert Q(".003701") < K(b) < K(a) < Q(".005719")
    assert exp_bounds(7 * (3 * b - 1))[0] ** 2 > 768
    assert Q(".00078") < Q(1, 768)
    assert Q(3, 4) ** 2 / 680 < Q(2, 64) ** 2
    assert (Q(3, 4) * (1 - 2 * a)) ** 2 * 768 < Q(4, 8) ** 2
    print("PASS exact 1/768 bounds", flush=True)


def tiles():
    rows = set()
    for n in range(500, 504):
        left, right = Q(n, 1024), Q(n + 1, 1024)
        low, high = A(left) / 768, A(right) / 680
        assert Q(".000151") < low < high < Q(".000179")
        low_k, high_k = K(right), K(left)
        for a in range(1, 22):
            p, P = max(Q(a, 8), Q(2, 9)), Q(a + 1, 8)
            for i in range(2):
                g, G = Q(i, 64), Q(i + 1, 64)
                if g * g * p > high or G * G * P < low:
                    continue
                for j in range(4):
                    d, D = Q(j, 8), Q(j + 1, 8)
                    if 2 * g * p * d > high_k or 2 * G * P * D < low_k:
                        continue
                    if (
                        4 * p * low * d * d > high_k**2
                        or 4 * P * high * D * D < low_k**2
                    ):
                        continue
                    rows.add((a, i, j))
    assert len(rows) == 42
    return sorted(rows)


def source(variant):
    s = previous.source(variant)
    if sha256(s.encode()).hexdigest() != DIGESTS[variant]:
        raise ValueError("Review the upstream 14z solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    sub("K.lo()>.00572", "K.lo()>.00572 || K.hi()<.0037")
    sub(
        "(G*G*P).lo()>.00030 || (G*G*P).hi()<.00010",
        "(G*G*P).lo()>.00018 || (G*G*P).hi()<.00015",
    )
    sub("double l=.48828125,r=.5;", "double l=.48828125,r=.4921875;")
    sub("t.lo()>.00238 || t.hi()<.00091", "(680*t).lo()>1 || (768*t).hi()<1")
    sub("((V-14*z).lo()>0 && (680*t).hi()<1) || (V-13*z).hi()<0", "(V-14*z).hi()<0")
    return s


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
    print("PASS 1/768", *totals, deepest)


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
    with TemporaryDirectory(prefix="pc3461-768-") as temp:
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
