"""Replay FOURTEEN_X.md on the low-volume P,g,D chart (Clang C++20)."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import thirteen_x
import large_x
from ten_x import audit


def margins():
    m = Q(125, 256)
    assert m == Q(".48828125") == Q(500, 1024)
    A = 2 * m**3 * (1 - m)
    K = 4 * A * (1 - m) * (1 - 2 * m)
    eps = Q(1, 2**50)
    assert K < Q(".00572") - eps
    assert Q(1, 1100) > Q(81, 2**32) > Q(1, 2**48)
    assert Q(".0009") + eps < Q(1, 1100) < Q(1, 680) < Q(".001471") - eps
    assert Q(".001302") + eps < Q(1, 768)
    assert Q(1, 2) / Q(3, 2) ** 2 == Q(2, 9) < Q(".223") - eps < Q(8, 32)
    assert Q(1, 3) - Q(5, 16) == Q(1, 48)
    assert large_x.exp_bounds(7 * (3 * m - 1))[1] ** 2 < 680
    assert large_x.exp_bounds(Q(7, 2))[1] ** 2 < 1100
    assert large_x.exp_bounds(Q(4))[0] ** 2 > 1100
    assert large_x.exp_bounds(Q(11, 4))[1] ** 2 < 680
    assert Q(".000107") + eps < A / 1100 < Q(1, 8 * 680) < Q(".000185") - eps
    assert 2 * (1 - m) * (1 - 2 * m) * 1100 < 27
    assert 4 * Q(".000107") > Q(".0004") + eps > Q(".0003") + eps
    assert Q(1, 1100) > Q(".0005") + eps
    assert Q(".000107") / Q(".223") > Q(1, 64) ** 2
    print("PASS axis and volume margins")


def source(level):
    s = thirteen_x.source(True, level)
    digests = [
        "3e2ecb4e9a611b7071dd3f39587c8eb115b73b62fbf71406ca6a6d6cff5c08da",
        "a41d9c2058da90b0e40ce54a672e84b8f9e98d750554d91aa1dd6a0ff4a3f637",
        "19007d48e55957a76212814e341fadeb9826531d01e1eb5039ab540f3e6bd160",
        "0ca8e105ac6c9e4da1fb5bb036adc694d20068097f4fea8140dba0e58963fe0d",
    ]
    if sha256(s.encode()).hexdigest() != digests[level]:
        raise ValueError("Parent solver changed")

    def sub(x, y):
        nonlocal s
        if s.count(x) != 1:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub(
        "P.hi()<.0006 || P.lo()>.223 || K.lo()>.0162 || (D-52*G).lo()>0",
        "P.hi()<.0004 || P.lo()>.223 || K.lo()>.00572 || (D-27*G).lo()>0",
    )
    sub(
        "(G*G*P).lo()>.00049 || (G*G*P).hi()<.000158",
        "(G*G*P).lo()>.000185 || (G*G*P).hi()<.000107",
    )
    sub("double l=.46484375,r=.5;", "double l=.48828125,r=.5;")
    sub("t.lo()>.00390625 || t.hi()<.00146", "t.lo()>.001471 || t.hi()<.0009")
    sub(
        "++restarts > " + str([5000, 7500, 30000, 150000][level]),
        "++restarts > " + str([1600, 3400, 12000, 70000][level]),
    )
    if level >= 3:
        sub(
            "(V-11*z).hi()<0 ||",
            "(V-11*z).hi()<0 || ((V-14*z).lo()>0 && t.hi()<.001302) ||",
        )
    return s


def basic_jobs():
    return [
        (n, i, j)
        for n in range(8)
        for i in range(1, 32)
        for j in range(32)
        if (n + 1) * (i + 1) ** 2 * 1000000 >= 107 * 32 * 64**2
        and n * i**2 * 1000000 <= 185 * 32 * 64**2
        and 2 * n * i * j * 100000 <= 572 * 32 * 64 * 8
        and j * 64 <= 27 * (i + 1) * 8
    ]


def children(blocks):
    return [
        (4 * n + a, 2 * i + b, 2 * j + c)
        for n, i, j in sorted(blocks)
        for a in range(4)
        for b in range(2)
        for c in range(2)
    ]


REFINE = [
    {
        (0, 4, 2),
        (0, 4, 3),
        (0, 4, 4),
        (0, 4, 5),
        (0, 4, 6),
        (0, 4, 7),
        (0, 4, 8),
        (0, 4, 9),
        (0, 4, 10),
        (0, 5, 4),
        (0, 5, 5),
        (0, 5, 6),
        (0, 5, 7),
        (0, 5, 8),
        (0, 5, 9),
        (0, 5, 10),
        (0, 5, 11),
        (0, 6, 6),
        (0, 6, 7),
        (0, 6, 8),
        (0, 6, 9),
        (0, 6, 10),
        (0, 7, 7),
        (0, 7, 8),
        (0, 8, 7),
        (0, 8, 8),
        (0, 9, 7),
        (0, 10, 7),
        (0, 10, 13),
        (0, 11, 7),
        (0, 11, 12),
        (0, 12, 6),
        (0, 12, 7),
        (0, 12, 10),
        (0, 13, 6),
        (0, 13, 7),
        (0, 14, 6),
        (0, 14, 7),
        (0, 15, 6),
        (0, 16, 5),
        (0, 16, 6),
        (0, 17, 5),
        (0, 18, 5),
        (0, 19, 5),
        (0, 20, 5),
        (0, 21, 4),
        (0, 21, 5),
        (0, 22, 0),
        (0, 22, 4),
        (0, 23, 0),
        (0, 24, 0),
        (0, 25, 0),
        (0, 26, 0),
        (0, 27, 0),
        (0, 31, 0),
        (0, 31, 1),
        (0, 31, 2),
        (0, 31, 3),
        (0, 31, 4),
        (0, 31, 5),
        (0, 31, 6),
        (0, 31, 7),
        (0, 31, 8),
        (0, 31, 9),
        (0, 31, 10),
        (0, 31, 11),
        (0, 31, 12),
        (0, 31, 13),
        (0, 31, 14),
        (0, 31, 15),
        (0, 31, 16),
        (0, 31, 17),
        (0, 31, 18),
        (0, 31, 19),
        (0, 31, 20),
        (0, 31, 21),
        (0, 31, 22),
        (0, 31, 23),
        (0, 31, 24),
        (0, 31, 25),
        (0, 31, 26),
        (0, 31, 27),
        (0, 31, 28),
        (0, 31, 29),
        (0, 31, 30),
        (0, 31, 31),
        (1, 2, 3),
        (1, 2, 4),
        (1, 2, 5),
        (1, 2, 6),
        (1, 2, 7),
        (1, 2, 8),
        (1, 3, 0),
        (1, 3, 1),
        (1, 3, 2),
        (1, 3, 3),
        (1, 3, 4),
        (1, 3, 5),
        (1, 3, 6),
        (1, 3, 7),
        (1, 3, 8),
        (1, 3, 9),
        (1, 4, 1),
        (1, 4, 2),
        (1, 4, 3),
        (1, 4, 4),
        (1, 4, 5),
        (1, 4, 6),
        (1, 4, 7),
        (1, 4, 8),
        (2, 2, 0),
        (2, 2, 1),
        (2, 2, 2),
        (2, 2, 3),
        (2, 2, 4),
        (2, 2, 5),
        (2, 2, 6),
        (2, 2, 7),
        (2, 3, 3),
        (2, 3, 4),
        (2, 3, 5),
        (2, 3, 6),
        (3, 1, 4),
        (3, 1, 5),
        (3, 2, 1),
        (3, 2, 2),
        (3, 2, 3),
        (3, 2, 4),
        (3, 2, 5),
        (3, 2, 6),
        (4, 1, 0),
        (4, 1, 1),
        (4, 1, 2),
        (4, 1, 3),
        (4, 1, 4),
        (4, 1, 5),
        (4, 2, 1),
        (4, 2, 2),
        (4, 2, 3),
        (4, 2, 4),
        (4, 2, 5),
        (5, 1, 0),
        (5, 1, 1),
        (5, 1, 2),
        (5, 1, 3),
        (5, 1, 4),
        (5, 1, 5),
        (5, 2, 1),
        (5, 2, 4),
        (6, 1, 0),
        (6, 1, 1),
        (6, 1, 2),
        (6, 1, 3),
        (6, 1, 4),
        (7, 1, 3),
        (7, 1, 4),
    },
    {
        (0, 31, 12),
        (0, 34, 11),
        (0, 35, 11),
        (0, 36, 11),
        (0, 37, 11),
        (0, 38, 10),
        (0, 39, 10),
        (0, 40, 10),
        (0, 41, 10),
        (0, 43, 9),
        (0, 44, 9),
        (0, 45, 9),
        (2, 9, 16),
        (2, 10, 16),
        (3, 8, 15),
        (3, 8, 16),
        (3, 9, 15),
        (3, 9, 16),
        (4, 7, 15),
        (4, 8, 15),
        (5, 6, 15),
        (5, 7, 14),
        (5, 7, 15),
        (6, 6, 14),
        (6, 7, 14),
        (7, 5, 14),
        (7, 6, 13),
        (7, 6, 14),
        (8, 5, 13),
        (8, 6, 13),
        (9, 5, 12),
        (9, 5, 13),
        (10, 4, 12),
        (10, 5, 12),
        (11, 4, 12),
        (11, 5, 12),
        (12, 4, 11),
        (12, 4, 12),
        (13, 4, 11),
        (14, 3, 11),
        (14, 4, 10),
        (14, 4, 11),
        (15, 3, 9),
        (15, 3, 10),
        (15, 3, 11),
        (15, 4, 9),
        (15, 4, 10),
        (15, 4, 11),
        (16, 3, 9),
        (16, 3, 10),
        (16, 3, 11),
        (16, 4, 9),
        (16, 4, 10),
        (17, 3, 9),
        (17, 3, 10),
        (17, 4, 9),
        (17, 4, 10),
        (18, 3, 9),
        (18, 3, 10),
        (18, 4, 9),
        (18, 4, 10),
        (19, 3, 9),
        (19, 3, 10),
        (19, 4, 9),
        (20, 3, 8),
        (20, 3, 9),
        (20, 3, 10),
        (21, 3, 8),
        (21, 3, 9),
        (21, 3, 10),
        (22, 3, 8),
        (22, 3, 9),
        (23, 3, 8),
        (23, 3, 9),
        (24, 3, 8),
        (24, 3, 9),
        (25, 2, 8),
        (25, 3, 8),
        (25, 3, 9),
        (26, 2, 8),
        (26, 3, 8),
        (26, 3, 9),
        (27, 2, 8),
        (27, 3, 7),
        (27, 3, 8),
        (28, 2, 8),
        (28, 3, 7),
        (28, 3, 8),
    },
    {
        (50, 8, 23),
        (51, 8, 23),
        (52, 8, 23),
        (53, 8, 23),
        (54, 8, 23),
        (57, 8, 22),
        (58, 8, 22),
        (59, 8, 22),
        (60, 8, 22),
        (61, 7, 22),
        (61, 8, 21),
        (61, 8, 22),
        (62, 7, 22),
        (62, 8, 21),
        (63, 7, 21),
        (63, 7, 22),
        (63, 8, 21),
        (64, 7, 21),
        (64, 8, 21),
        (65, 7, 21),
        (65, 8, 21),
        (66, 7, 21),
        (66, 8, 21),
        (67, 7, 20),
        (67, 7, 21),
        (68, 7, 20),
        (68, 7, 21),
        (68, 8, 20),
        (69, 7, 20),
        (69, 7, 21),
        (70, 7, 19),
        (70, 7, 20),
        (70, 7, 21),
        (71, 7, 19),
        (71, 7, 20),
        (72, 7, 19),
        (72, 7, 20),
        (73, 7, 19),
        (73, 7, 20),
        (74, 6, 19),
        (74, 7, 19),
        (74, 7, 20),
        (75, 6, 19),
        (75, 7, 19),
        (75, 7, 20),
        (76, 6, 19),
        (76, 7, 19),
        (77, 6, 19),
        (77, 7, 19),
        (78, 6, 19),
        (78, 7, 19),
        (79, 6, 19),
        (79, 7, 19),
        (80, 7, 19),
        (81, 7, 19),
        (82, 7, 18),
        (82, 7, 19),
        (83, 6, 18),
        (83, 6, 19),
        (83, 7, 18),
        (83, 7, 19),
        (84, 6, 18),
        (84, 6, 19),
        (84, 7, 18),
        (84, 7, 19),
        (85, 6, 18),
        (85, 6, 19),
        (85, 7, 18),
        (85, 7, 19),
        (86, 6, 18),
        (86, 6, 19),
        (86, 7, 18),
        (87, 6, 18),
        (87, 6, 19),
        (87, 7, 18),
        (88, 6, 18),
        (88, 6, 19),
        (88, 7, 18),
        (89, 6, 18),
        (89, 6, 19),
        (89, 7, 18),
        (90, 6, 18),
        (90, 6, 19),
        (90, 7, 18),
        (91, 6, 18),
        (91, 7, 17),
        (91, 7, 18),
        (92, 6, 17),
        (92, 6, 18),
        (92, 7, 17),
        (93, 6, 17),
        (93, 6, 18),
        (93, 7, 17),
        (94, 6, 17),
        (94, 6, 18),
        (94, 7, 17),
        (95, 6, 17),
        (95, 6, 18),
        (95, 7, 17),
        (96, 6, 17),
        (96, 7, 17),
        (97, 6, 17),
        (97, 7, 17),
        (98, 6, 17),
        (98, 7, 17),
        (99, 6, 17),
        (100, 6, 17),
        (101, 6, 17),
        (102, 6, 16),
        (103, 6, 16),
        (104, 5, 16),
        (104, 6, 16),
        (105, 5, 16),
        (105, 6, 16),
        (106, 5, 16),
        (106, 6, 16),
        (107, 5, 16),
        (107, 6, 16),
        (108, 5, 16),
        (108, 6, 16),
        (109, 5, 16),
        (109, 6, 16),
        (110, 5, 16),
        (110, 6, 16),
        (111, 5, 16),
        (111, 6, 16),
        (112, 5, 16),
        (113, 5, 16),
        (114, 5, 16),
    },
]


def partition():
    active = set(basic_jobs())
    for k in range(len(REFINE) + 1):
        replace = REFINE[k] if k < len(REFINE) else set()
        if not replace <= active:
            raise ValueError(f"Missing parent at level {k}")
        yield "low" + str(k), sorted(active - replace)
        active = set(children(replace))


def jobs(part):
    return dict(partition())[part]


def grid_checks():
    direct = set()
    for n in range(8):
        p, P = Q(n, 32), Q(n + 1, 32)
        for i in range(1, 32):
            g, G = Q(i, 64), Q(i + 1, 64)
            if g * g * p > Q(".000185") or G * G * P < Q(".000107"):
                continue
            for j in range(32):
                d = Q(j, 8)
                if 2 * g * p * d <= Q(".00572") and d / G <= 27:
                    direct.add((n, i, j))
    assert set(basic_jobs()) == direct and len(direct) == 985
    for k, (part, active) in enumerate(partition()):
        assert part == "low" + str(k)
        split = REFINE[k] if k < len(REFINE) else set()
        assert not set(active) & split and direct == set(active) | split
        direct = set(children(split))
        assert len(direct) == 16 * len(split)
        assert {(a // 4, b // 2, c // 2) for a, b, c in direct} == split
        assert all(
            0 <= a < 8 * 4**k and 2**k <= b < 32 * 2**k and 0 <= c < 32 * 2**k
            for a, b, c in active
        )
    assert not direct
    print("PASS rational grid and subdivisions")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    choices = [part for part, rows in partition()]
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
            cpp.write_text(source(int(part[-1])))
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
