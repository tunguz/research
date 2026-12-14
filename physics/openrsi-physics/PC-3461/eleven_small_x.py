"""Replay the high-m jet test in ELEVEN_SMALL_X.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
from ten_band import A, K, exp_bounds
import ten_band


def jobs():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    m0 = Q(15, 32)
    assert K(m0) < Q(".014539")
    assert Q(8, 9) * m0 * (1 - m0) > Q(".221")
    lo = 1 / exp_bounds(Q(11, 2))[1]
    hi = 1 / exp_bounds(10 * (3 * m0 - 1))[0]
    assert lo > Q(".00401") > Q(1, 16) ** 2 > Q(81, 2**32) > Q(1, 2**48)
    assert hi < Q(".01799")
    assert Q(3, 4) ** 2 * hi < Q(7, 64) ** 2
    assert Q(1, 2) * Q(1, 16) * Q(3, 2) * 16 == Q(6, 8)
    rows = set()
    for n in range(480, 512):
        left, r = Q(n, 1024), Q(n + 1, 1024)
        low = A(left) / exp_bounds(11 * (3 * r - 1))[1]
        high = A(r) / exp_bounds(10 * (3 * left - 1))[0]
        assert Q(".000441") < low < high < Q(".002159")
        lower, upper = K(r), K(left)
        for a in range(1, 22):
            p, P = max(Q(a, 8), Q(8, 9) * left * (1 - left)), Q(a + 1, 8)
            for i in range(7):
                g, G = Q(i, 64), Q(i + 1, 64)
                if g * g * p > high or G * G * P < low:
                    continue
                for j in range(6):
                    d, D = Q(j, 8), Q(j + 1, 8)
                    if 2 * g * p * d > upper or 2 * G * P * D < lower:
                        continue
                    if (
                        4 * p * low * d * d > upper**2
                        or 4 * P * high * D * D < lower**2
                    ):
                        continue
                    rows.add((a, i, j))
    assert len(rows) == 104
    return sorted(rows)


def source():
    s = ten_band.source("axis")
    if sha256(s.encode()).hexdigest() != (
        "fef4ed09003611e565766199634e32a26154e94da68e2900e92968767309aa20"
    ):
        raise ValueError("Review the upstream solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    sub("P.hi()<.03125", "P.hi()<.22")
    sub(
        "(G*G*P).lo()>.0033 || (G*G*P).hi()<.0006",
        "(G*G*P).lo()>.00216 || (G*G*P).hi()<.00044",
    )
    sub(
        "t.lo()>.0625 || t.hi()<.0065 || (4*P-2*l*(1-l)).hi()<0",
        "t.lo()>.018 || t.hi()<.004 || (2.25*P-2*l*(1-l)).hi()<0",
    )
    sub("(V-10*z).lo()>0", "(V-11*z).lo()>0")
    sub("(V-9*z).hi()<0", "(V-10*z).hi()<0")
    return s


def audit(lines):
    expected = set(jobs())
    totals = [0] * 7
    level = 0
    for line in lines:
        status, *fields = line.split()
        *key, nodes, germs, steps, good, drops, cuts, depth = map(int, fields)
        if status != "PASS" or tuple(key) not in expected:
            raise ValueError(line)
        expected.remove(tuple(key))
        counts = (1, nodes, germs, steps, good, drops, cuts)
        if (
            min(counts) < 0
            or not 0 <= depth <= 55
            or nodes != 2 * (good + drops + cuts) - 1
            or not good + drops <= germs <= nodes - cuts
        ):
            raise ValueError(line)
        totals = [x + y for x, y in zip(totals, counts)]
        level = max(level, depth)
    if expected:
        raise ValueError(f"Missing {len(expected)} tiles")
    print("Tiles, nodes, axis attempts, steps, tangent tests, exclusions, cuts, depth")
    print("PASS", *totals, level)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=4)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    args = ap.parse_args()
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines())
        return
    if args.source:
        with args.source.open("x") as f:
            f.write(source())
        return
    with TemporaryDirectory(prefix="pc3461-eleven-") as root:
        cpp = Path(root) / "jet.cpp"
        cpp.write_text(source())
        binary = cpp.with_suffix("")
        compile_cpp(cpp, binary)

        def attempt(key):
            res = run([binary, *map(str, key)], text=True, stdout=-1)
            if res.returncode or res.stdout.split()[:4] != ["PASS", *map(str, key)]:
                raise RuntimeError(f"Unresolved {key}\n{res.stdout}")
            return res.stdout.strip()

        with ThreadPoolExecutor(args.jobs) as pool:
            lines = list(pool.map(attempt, jobs()))
        audit(lines)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
