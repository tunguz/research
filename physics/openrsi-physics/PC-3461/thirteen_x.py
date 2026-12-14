"""Replay THIRTEEN_X.md using the P,g,D axis chart (Clang C++20)."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import axis_tail
import large_x
from ten_x import audit


def margins():
    m = Q(119, 256)
    assert m == Q(".46484375") == Q(476, 1024)
    A = 2 * m**3 * (1 - m)
    K = 4 * A * (1 - m) * (1 - 2 * m)
    # Decimal constants in the solver can move by this absolute margin.
    eps = Q(1, 2**50)
    assert K < Q(".0162") - eps
    assert Q(1, 680) > Q(81, 2**32) > Q(1, 2**48)
    assert Q(1, 680) > Q(".00146") + eps > Q(".0005") + eps
    assert Q(1, 2) / Q(3, 2) ** 2 == Q(2, 9) < Q(".223") - eps < Q(8, 32)
    assert Q(1, 3) - Q(5, 16) == Q(1, 48)
    assert large_x.exp_bounds(Q(13, 4))[1] ** 2 < 680
    assert large_x.exp_bounds(Q(7, 2))[0] ** 2 > 680
    for t0, t1, b, B, r, i, p in [
        (Q(1, 256), Q(1, 128), ".00041", ".00098", 20, 2, ".0016"),
        (Q(1, 680), Q(1, 256), ".000158", ".00049", 52, 1, ".0006"),
    ]:
        assert Q(b) + eps < A * t0 < Q(1, 8) * t1 < Q(B) - eps
        assert 2 * (1 - m) * (1 - 2 * m) / t0 < r
        assert 4 * Q(b) > Q(p) + eps > Q(".0003") + eps
        assert Q(b) / Q(".223") > Q(i, 64) ** 2
    print("PASS axis and volume margins")


def source(low, level):
    s = axis_tail.source("end")
    if (
        sha256(s.encode()).hexdigest()
        != "e60ebbe5de46ec3260a9d051df8632670ea0594f5a88c1f3fd0729fea954efa4"
    ):
        raise ValueError("Parent solver changed")

    def sub(x, y, k=1):
        nonlocal s
        if s.count(x) != k:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub(
        "P.hi()<.0018 || P.lo()>.223 || K.lo()>.00981 || (D-6*G).lo()>0",
        "P.hi()<.0006 || P.lo()>.223 || K.lo()>.0162 || (D-52*G).lo()>0"
        if low
        else "P.hi()<.0016 || P.lo()>.223 || K.lo()>.0162 || (D-20*G).lo()>0",
    )
    sub(
        "(G*G*P).lo()>.001 || (G*G*P).hi()<.00045",
        "(G*G*P).lo()>.00049 || (G*G*P).hi()<.000158"
        if low
        else "(G*G*P).lo()>.00098 || (G*G*P).hi()<.00041",
    )
    sub("double l=.4794921875,r=.5;", "double l=.46484375,r=.5;")
    sub(
        "t.lo()>.0078125 || t.hi()<.004",
        "t.lo()>.00390625 || t.hi()<.00146"
        if low
        else "t.lo()>.0078125 || t.hi()<.00390625",
    )
    sub("t.lo() > .003 && P.lo() > .001", "t.lo() > .0005 && P.lo() > .0003")
    sub("(V-10*z).hi()<0 || (V-11*z).lo()>0", "(V-11*z).hi()<0")
    sub(
        "double x = a.G.r, y = L.r * 8, z = J.r * 4;",
        "double x = a.G.r*(P.x<.02?32:4), y = L.r * 8, z = J.r * 4;",
    )
    n, i, j = 32 * 4**level, 64 * 2**level, 8 * 2**level
    sub(
        "n<0 || n>7 || i<2 || i>31 || j<0 || j>=24",
        f"n<0 || n>={n // 4} || i<{i // 64} || i>={i // 2} || j<0 || j>={4 * j}",
    )
    sub("I((n+.5)/32,1./64)", f"I((n+.5)/{n},1./{2 * n})", 2)
    sub("double d=1./64;", f"double d=1./{i};")
    sub("I((j+.5)/8,1./16)", f"I((j+.5)/{j},1./{2 * j})")
    sub("++restarts > 12000", "++restarts > " + str([5000, 7500, 30000, 150000][level]))
    return s


def basic_jobs(low):
    b, B, r = (158, 490, 52) if low else (410, 980, 20)
    return [
        (n, i, j)
        for n in range(8)
        for i in range(1 if low else 2, 32)
        for j in range(32)
        if (n + 1) * (i + 1) ** 2 * 1000000 >= b * 32 * 64**2
        and n * i**2 * 1000000 <= B * 32 * 64**2
        and 2 * n * i * j * 10000 <= 162 * 32 * 64 * 8
        and j * 64 <= r * (i + 1) * 8
    ]


def children(blocks):
    return [
        (4 * n + a, 2 * i + b, 2 * j + c)
        for n, i, j in sorted(blocks)
        for a in range(4)
        for b in range(2)
        for c in range(2)
    ]


REFINE = {
    False: [
        {
            (1, 6, 6),
            (1, 7, 6),
            (1, 8, 6),
            (2, 4, 5),
            (2, 5, 5),
            (2, 5, 6),
            (2, 6, 5),
            (2, 6, 6),
            (3, 3, 5),
            (3, 4, 4),
            (3, 4, 5),
            (3, 4, 6),
            (3, 5, 4),
            (3, 5, 5),
            (4, 3, 4),
            (4, 3, 5),
            (4, 4, 4),
            (4, 4, 5),
            (4, 5, 4),
            (5, 3, 4),
            (5, 3, 5),
            (5, 4, 4),
            (6, 2, 3),
            (6, 2, 4),
            (6, 3, 3),
            (6, 3, 4),
            (6, 4, 3),
            (6, 4, 4),
            (7, 2, 3),
            (7, 3, 3),
            (7, 4, 3),
        },
        {
            (17, 7, 9),
            (17, 8, 9),
            (17, 9, 9),
            (18, 9, 9),
            (19, 7, 8),
            (19, 7, 9),
            (19, 9, 9),
            (20, 7, 8),
            (20, 7, 9),
            (20, 8, 8),
            (21, 6, 8),
            (21, 7, 8),
            (21, 8, 8),
            (21, 9, 8),
            (22, 6, 8),
            (22, 7, 8),
            (22, 8, 8),
            (23, 6, 8),
            (23, 7, 8),
            (23, 8, 8),
            (24, 6, 8),
            (24, 7, 8),
            (24, 8, 8),
            (25, 6, 8),
            (25, 7, 7),
            (25, 7, 8),
            (25, 8, 7),
            (25, 8, 8),
            (26, 6, 7),
            (26, 6, 8),
            (26, 7, 7),
            (26, 8, 7),
            (27, 6, 7),
            (27, 7, 7),
            (27, 8, 7),
            (28, 5, 7),
            (28, 6, 7),
            (28, 7, 7),
        },
    ],
    True: [
        {
            (0, 5, 7),
            (0, 6, 7),
            (0, 7, 7),
            (0, 8, 7),
            (0, 9, 7),
            (0, 10, 7),
            (0, 18, 5),
            (0, 19, 5),
            (0, 20, 5),
            (0, 21, 4),
            (0, 22, 4),
            (1, 3, 6),
            (1, 3, 7),
            (1, 4, 2),
            (1, 4, 3),
            (1, 4, 4),
            (1, 4, 5),
            (1, 4, 6),
            (1, 4, 7),
            (1, 5, 3),
            (1, 5, 4),
            (1, 5, 5),
            (1, 5, 6),
            (1, 5, 7),
            (1, 6, 6),
            (1, 6, 7),
            (2, 2, 6),
            (2, 3, 3),
            (2, 3, 4),
            (2, 3, 5),
            (2, 3, 6),
            (2, 3, 7),
            (2, 3, 8),
            (2, 4, 4),
            (2, 4, 5),
            (2, 4, 6),
            (3, 2, 4),
            (3, 2, 5),
            (3, 2, 6),
            (3, 2, 7),
            (3, 2, 8),
            (3, 3, 4),
            (3, 3, 5),
            (3, 3, 6),
            (3, 3, 7),
            (3, 4, 5),
            (4, 2, 4),
            (4, 2, 5),
            (4, 2, 6),
            (4, 2, 7),
            (4, 2, 8),
            (4, 2, 9),
            (4, 2, 10),
            (4, 3, 4),
            (4, 3, 5),
            (4, 3, 6),
            (5, 1, 4),
            (5, 2, 2),
            (5, 2, 3),
            (5, 2, 4),
            (5, 2, 5),
            (5, 2, 6),
            (5, 3, 4),
            (5, 3, 5),
            (6, 1, 3),
            (6, 1, 4),
            (6, 2, 2),
            (6, 2, 3),
            (6, 2, 4),
            (6, 2, 5),
            (6, 2, 6),
            (6, 3, 4),
            (7, 1, 3),
            (7, 1, 4),
            (7, 2, 3),
            (7, 2, 4),
        },
        {
            (8, 6, 13),
            (9, 6, 12),
            (9, 7, 12),
            (10, 6, 12),
            (10, 7, 12),
            (11, 7, 11),
            (12, 6, 11),
            (12, 7, 11),
            (13, 5, 11),
            (13, 6, 11),
            (14, 5, 11),
            (14, 6, 10),
            (14, 7, 10),
            (15, 5, 10),
            (15, 6, 10),
            (15, 7, 10),
            (16, 4, 10),
            (16, 5, 9),
            (16, 5, 10),
            (16, 6, 10),
            (17, 4, 10),
            (17, 5, 9),
            (17, 5, 10),
            (17, 5, 11),
            (17, 6, 9),
            (17, 6, 10),
            (18, 4, 9),
            (18, 4, 10),
            (18, 5, 9),
            (18, 5, 10),
            (18, 5, 11),
            (18, 6, 9),
            (18, 6, 10),
            (19, 4, 9),
            (19, 5, 9),
            (19, 5, 10),
            (19, 6, 9),
            (20, 4, 9),
            (20, 5, 8),
            (20, 5, 9),
            (20, 5, 10),
            (20, 6, 9),
            (21, 4, 8),
            (21, 4, 9),
            (21, 5, 8),
            (21, 5, 9),
            (21, 5, 10),
            (21, 6, 8),
            (21, 6, 9),
            (22, 3, 9),
            (22, 4, 8),
            (22, 4, 9),
            (22, 5, 8),
            (22, 5, 9),
            (22, 5, 10),
            (22, 6, 8),
            (23, 3, 8),
            (23, 4, 8),
            (23, 4, 9),
            (23, 5, 8),
            (23, 5, 9),
            (23, 6, 8),
            (24, 3, 8),
            (24, 4, 8),
            (24, 5, 8),
            (24, 5, 9),
            (25, 3, 8),
            (25, 4, 8),
            (25, 5, 8),
            (26, 3, 8),
            (26, 4, 8),
            (26, 5, 8),
            (27, 3, 8),
            (27, 4, 7),
            (27, 4, 8),
            (27, 5, 7),
            (27, 5, 8),
            (28, 3, 7),
            (28, 3, 8),
            (28, 4, 7),
            (28, 4, 8),
            (28, 5, 7),
        },
        {
            (39, 14, 25),
            (40, 14, 24),
            (41, 14, 24),
            (42, 14, 24),
            (43, 14, 24),
            (46, 14, 23),
            (46, 15, 23),
            (47, 14, 23),
            (47, 15, 23),
            (48, 15, 23),
            (49, 14, 23),
            (49, 15, 23),
            (63, 10, 21),
            (64, 9, 21),
            (64, 10, 21),
            (65, 9, 21),
            (65, 10, 20),
            (66, 10, 20),
            (67, 10, 20),
            (68, 9, 20),
            (68, 10, 20),
            (69, 9, 20),
            (69, 10, 20),
            (70, 9, 20),
            (70, 10, 20),
        },
    ],
}


def levels(low):
    return ("low" if low else "high"), len(REFINE[low]) + 1


def partition(low):
    label, count = levels(low)
    active = set(basic_jobs(low))
    for k in range(count):
        replace = REFINE[low][k] if k < count - 1 else set()
        if not replace <= active:
            raise ValueError(f"Missing parent at {label}, level {k}")
        yield label + str(k), sorted(active - replace)
        active = set(children(replace))


def jobs(part):
    return dict(partition(part.startswith("low")))[part]


def grid_checks():
    for low in [False, True]:
        start = 1 if low else 2
        b, B, r = (
            (Q(".000158"), Q(".00049"), 52) if low else (Q(".00041"), Q(".00098"), 20)
        )
        direct = set()
        for n in range(8):
            p, P = Q(n, 32), Q(n + 1, 32)
            for i in range(start, 32):
                g, G = Q(i, 64), Q(i + 1, 64)
                if g * g * p > B or G * G * P < b:
                    continue
                for j in range(32):
                    d = Q(j, 8)
                    if 2 * g * p * d <= Q(".0162") and d / G <= r:
                        direct.add((n, i, j))
        assert set(basic_jobs(low)) == direct and len(direct) == (1302 if low else 1078)
        label, count = levels(low)
        for k, (part, active) in enumerate(partition(low)):
            assert part == label + str(k)
            split = REFINE[low][k] if k < count - 1 else set()
            assert not set(active) & split and direct == set(active) | split
            direct = set(children(split))
            assert len(direct) == 16 * len(split)
            assert {(a // 4, b // 2, c // 2) for a, b, c in direct} == split
            assert all(
                0 <= a < 8 * 4**k
                and start * 2**k <= b < 32 * 2**k
                and 0 <= c < 32 * 2**k
                for a, b, c in active
            )
        assert not direct
    print("PASS rational grid and subdivisions")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    choices = [part for low in [False, True] for part, rows in partition(low)]
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--part", choices=choices)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--audit", type=Path)
    args = ap.parse_args()
    margins()
    grid_checks()
    parts = (args.part,) if args.part else choices
    if args.audit:
        print("Log audit only")
        audit(args.audit.read_text().splitlines(), parts, jobs)
        return

    with TemporaryDirectory(prefix="pc3461-axis-volume-") as tmp:
        folder = Path(tmp)
        if args.source:
            args.source.mkdir()
        for part in parts:
            cpp = (args.source or folder) / (part + ".cpp")
            cpp.write_text(source(part.startswith("low"), int(part[-1])))
            if not args.source:
                compile_cpp(cpp, folder / part)
        if args.source:
            return

        def attempt(job):
            part, key = job
            res = run([folder / part, *map(str, key)], text=True, stdout=-1)
            if res.returncode or res.stdout.split()[:4] != ["PASS", *map(str, key)]:
                raise RuntimeError(
                    f"Unresolved {job}, exit {res.returncode}\n{res.stdout}"
                )
            return part + " " + res.stdout.strip()

        def priority(job):
            part, (n, i, j) = job
            k = int(part[-1])
            return (-k, abs(n / 4**k - 4) + abs(i / 2**k - 5) + abs(j / 2**k - 4))

        targets = [(p, k) for p in parts for k in jobs(p)]
        ordered = sorted(targets, key=priority)
        with ThreadPoolExecutor(args.jobs) as pool:
            results = dict(zip(ordered, pool.map(attempt, ordered)))
        rows = [results[k] for k in targets]
        audit(rows, parts, jobs)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
