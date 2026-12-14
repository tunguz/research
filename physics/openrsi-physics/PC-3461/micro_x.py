"""Interval replay for MICRO_X.md on the large-X side with S at least two."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import far_x
import fifteen_small_x
import ratio_flow
from large_x import exp_bounds
from middle_flow import compile_cpp
from thirteen_x import children
from ten_x import audit

TINY = far_x.Band(
    511,
    1048576,
    65536,
    "0x1p-20",
    "0x1p-16",
    ".000488",
    ".0000001180",
    ".0000019100",
    512,
    ".00000047",
    ".0000005",
    ".0000002",
    0,
    1061,
)


def scalar():
    s = ratio_flow.source(8)
    if (
        sha256(s.encode()).hexdigest()
        != "c104ade349e2b986bf05ca8302e886f3bdf7f2259721f1ca981881ad13bf02fc"
    ):
        raise ValueError("Changed scalar solver")

    def sub(a, b):
        nonlocal s
        if s.count(a) != 1:
            raise ValueError(a)
        s = s.replace(a, b)

    sub(
        "if (q.lo() < 0 || g.lo() < 0 || g.r > .2)",
        """if(r.hi()<0 && (r*r-8*q).lo()>0)return true;
        if (q.lo() < 0 || g.r > .2)""",
    )
    sub("if((112*A*P*D*D).hi()<1.)", "if(t.lo()>.001303)")
    sub("I(2.,2.), I(.5,.5)", "I(.03125,.03125), I(.25,.25)")
    sub("n > 63", "n > 31")
    return s


def source(k):
    s = far_x.source_for(TINY, min(3, k))

    def sub(a, b):
        nonlocal s
        if s.count(a) != 1:
            raise ValueError(a)
        s = s.replace(a, b)

    if k >= 2:
        sub("P.hi()<.00000047", "(P.hi()<.0078125 && D.hi()<.0625) || P.hi()<.00000047")
        sub("else if(P.lo()<=0 || (t.lo()", "else if(P.lo()<=.0000002 || (t.lo()")
        sub("start(j, t, 24, .375, sh)", "start(j, t, 28, .5, sh)")
        s = fifteen_small_x.adjoint(s)

    if k == 4:
        sub(
            "n>=512 || i<0 || i>=256 || j<0 || j>=256",
            "n>=2048 || i<0 || i>=512 || j<0 || j>=512",
        )
        sub("u.originalP=I((n+.5)/2048,1./4096)", "u.originalP=I((n+.5)/8192,1./16384)")
        sub("I((n+.5)/2048,1./4096)", "I((n+.5)/8192,1./16384)")
        sub("double d=1./512;", "double d=1./1024;")
        sub("I((j+.5)/64,1./128)", "I((j+.5)/128,1./256)")
        sub("++restarts > 120000", "++restarts > 150000")
        sub("start(j, t, 28, .5, sh)", "start(j, t, 30, .5625, sh)")
        sub(
            "    I &v = prefer == 0",
            """    if ((prefer==2 && J.r<L.r*.25) || (prefer==0 && a.G.r<L.r/64)) prefer=1;
    I &v = prefer == 0""",
        )
    return s


def basic_jobs():
    return far_x.basic_jobs(TINY)


def margins():
    far_x.margins_for(TINY)
    assert Q(".0078125") == Q(1, 128) and Q(".0625") == Q(1, 16)
    assert exp_bounds(Q(27, 8))[1] ** 4 < 2**20
    assert Q(1, 768) + Q(1, 2**50) < Q(".001303")


REFINE = [
    {
        (0, 0, 0),
        (0, 0, 1),
        (0, 0, 2),
        (0, 0, 3),
        (0, 0, 4),
        (0, 0, 5),
        (0, 0, 6),
        (0, 0, 7),
        (0, 0, 8),
        (0, 0, 9),
        (0, 0, 10),
        (0, 0, 11),
        (0, 0, 12),
        (0, 0, 13),
        (0, 0, 14),
        (0, 0, 15),
        (0, 0, 16),
        (0, 0, 17),
        (0, 0, 18),
        (0, 0, 19),
        (0, 0, 20),
        (0, 1, 0),
        (0, 1, 4),
        (0, 1, 5),
        (0, 1, 6),
        (0, 1, 7),
        (0, 1, 8),
        (0, 1, 9),
        (0, 1, 10),
        (0, 1, 11),
        (0, 1, 12),
        (0, 1, 13),
        (0, 1, 14),
        (0, 1, 15),
        (0, 1, 16),
        (0, 1, 17),
        (0, 1, 18),
        (0, 2, 0),
        (0, 2, 8),
        (0, 2, 9),
        (0, 2, 10),
        (0, 2, 11),
        (0, 3, 0),
        (0, 3, 7),
        (0, 3, 8),
        (0, 3, 9),
        (0, 3, 10),
        (0, 4, 0),
        (0, 4, 7),
        (0, 4, 8),
        (0, 4, 9),
        (0, 5, 0),
        (0, 5, 7),
        (0, 5, 8),
        (0, 5, 9),
        (0, 6, 0),
        (0, 6, 7),
        (0, 6, 8),
        (0, 7, 0),
        (0, 7, 6),
        (0, 7, 7),
        (0, 7, 8),
        (0, 8, 0),
        (0, 8, 6),
        (0, 8, 7),
        (0, 9, 0),
        (0, 9, 7),
        (0, 10, 0),
        (0, 10, 6),
        (0, 10, 7),
        (0, 11, 0),
        (0, 11, 5),
        (0, 11, 6),
        (0, 12, 0),
        (0, 12, 5),
        (0, 12, 6),
        (0, 13, 0),
        (0, 13, 5),
        (0, 13, 6),
        (0, 14, 0),
        (0, 14, 5),
        (0, 15, 0),
        (0, 15, 4),
        (0, 15, 5),
        (0, 16, 0),
        (0, 16, 4),
        (0, 16, 5),
        (0, 17, 0),
        (0, 17, 4),
        (0, 18, 0),
        (0, 18, 4),
        (0, 19, 0),
        (0, 19, 3),
        (0, 19, 4),
        (0, 20, 0),
        (0, 20, 3),
        (0, 21, 0),
        (0, 22, 0),
        (0, 23, 0),
        (0, 24, 0),
        (0, 25, 0),
        (1, 0, 0),
        (1, 0, 1),
        (1, 0, 2),
        (1, 0, 3),
        (1, 0, 4),
        (1, 0, 5),
        (1, 0, 6),
        (1, 0, 7),
        (2, 0, 0),
        (2, 0, 1),
        (2, 0, 2),
        (2, 0, 3),
        (2, 0, 4),
        (2, 0, 5),
        (3, 0, 0),
        (3, 0, 1),
        (3, 0, 2),
        (3, 0, 3),
        (3, 0, 4),
        (4, 0, 0),
        (4, 0, 1),
        (4, 0, 2),
        (4, 0, 3),
        (5, 0, 0),
        (5, 0, 1),
        (5, 0, 2),
        (5, 0, 3),
        (6, 0, 0),
        (6, 0, 1),
        (6, 0, 2),
        (6, 0, 3),
        (7, 0, 0),
        (7, 0, 1),
        (7, 0, 2),
    },
    {
        (0, 0, 8),
        (0, 0, 9),
        (0, 0, 10),
        (0, 0, 11),
        (0, 0, 12),
        (0, 0, 13),
        (0, 0, 14),
        (0, 0, 15),
        (0, 0, 16),
        (0, 0, 17),
        (0, 0, 18),
        (0, 0, 19),
        (0, 0, 20),
        (0, 0, 21),
        (0, 0, 22),
        (0, 0, 23),
        (0, 0, 24),
        (0, 0, 25),
        (0, 0, 26),
        (0, 0, 27),
        (0, 0, 28),
        (0, 0, 29),
        (0, 0, 30),
        (0, 0, 31),
        (0, 0, 32),
        (0, 0, 33),
        (0, 0, 34),
        (0, 1, 9),
        (0, 1, 10),
        (0, 1, 11),
        (0, 1, 12),
        (0, 1, 13),
        (0, 1, 14),
        (0, 1, 15),
        (0, 1, 16),
        (0, 1, 17),
        (0, 1, 18),
        (0, 1, 19),
        (0, 1, 20),
        (0, 1, 21),
        (0, 1, 22),
        (0, 1, 23),
        (0, 1, 24),
        (0, 1, 25),
        (0, 1, 26),
        (0, 1, 27),
        (0, 1, 28),
        (0, 1, 29),
        (0, 2, 16),
        (0, 2, 17),
        (0, 2, 18),
        (0, 2, 19),
        (0, 2, 20),
        (0, 2, 21),
        (0, 2, 22),
        (0, 2, 23),
        (0, 2, 24),
        (0, 3, 21),
        (0, 4, 21),
        (0, 5, 20),
        (0, 5, 21),
        (0, 6, 20),
        (0, 7, 0),
        (0, 7, 16),
        (0, 7, 17),
        (0, 7, 18),
        (0, 7, 19),
        (0, 8, 0),
        (0, 8, 14),
        (0, 8, 15),
        (0, 8, 16),
        (0, 8, 17),
        (0, 8, 19),
        (0, 9, 0),
        (0, 9, 15),
        (0, 9, 16),
        (0, 9, 17),
        (0, 10, 0),
        (0, 10, 15),
        (0, 10, 18),
        (0, 10, 19),
        (0, 11, 0),
        (0, 11, 15),
        (0, 11, 16),
        (0, 11, 17),
        (0, 11, 18),
        (0, 12, 0),
        (0, 12, 15),
        (0, 12, 17),
        (0, 13, 0),
        (0, 13, 14),
        (0, 13, 15),
        (0, 13, 16),
        (0, 14, 0),
        (0, 14, 13),
        (0, 14, 14),
        (0, 14, 15),
        (0, 14, 16),
        (0, 15, 0),
        (0, 15, 13),
        (0, 15, 14),
        (0, 15, 15),
        (0, 16, 0),
        (0, 16, 13),
        (0, 16, 14),
        (0, 17, 0),
        (0, 18, 0),
        (0, 19, 0),
        (0, 20, 0),
        (0, 21, 0),
        (0, 22, 0),
        (0, 23, 0),
        (0, 24, 0),
        (0, 25, 0),
        (0, 26, 0),
        (0, 27, 0),
        (0, 28, 0),
        (0, 29, 0),
        (0, 30, 0),
        (0, 31, 0),
        (0, 32, 0),
        (0, 33, 0),
        (0, 34, 0),
        (0, 35, 0),
        (0, 36, 0),
        (0, 37, 0),
        (0, 38, 0),
        (0, 39, 0),
        (0, 40, 0),
        (0, 41, 0),
        (0, 42, 0),
        (0, 43, 0),
        (0, 44, 0),
        (0, 45, 0),
        (0, 46, 0),
        (0, 47, 0),
        (0, 48, 0),
        (0, 49, 0),
        (0, 50, 0),
        (1, 0, 0),
        (1, 0, 1),
        (1, 0, 6),
        (1, 0, 7),
        (1, 0, 8),
        (1, 0, 9),
        (1, 0, 10),
        (1, 0, 11),
        (1, 0, 12),
        (1, 0, 13),
        (1, 0, 14),
        (1, 0, 15),
        (1, 0, 16),
        (1, 0, 17),
        (1, 0, 18),
        (1, 0, 19),
        (1, 0, 20),
        (1, 0, 21),
        (1, 0, 22),
        (1, 0, 23),
        (1, 0, 24),
        (1, 0, 25),
        (1, 0, 26),
        (1, 1, 10),
        (1, 1, 11),
        (1, 1, 12),
        (1, 1, 13),
        (1, 1, 14),
        (1, 1, 15),
        (1, 1, 16),
        (1, 1, 17),
        (1, 1, 18),
        (1, 1, 19),
        (1, 1, 20),
        (1, 1, 21),
        (1, 1, 22),
        (1, 1, 23),
        (1, 1, 24),
        (2, 0, 0),
        (2, 0, 8),
        (2, 0, 9),
        (2, 0, 10),
        (2, 0, 11),
        (2, 0, 12),
        (2, 0, 13),
        (2, 0, 14),
        (2, 0, 15),
        (2, 0, 16),
        (2, 0, 17),
        (2, 0, 18),
        (2, 0, 19),
        (2, 0, 20),
        (2, 0, 21),
        (2, 0, 22),
        (2, 1, 17),
        (2, 1, 18),
        (2, 1, 19),
        (2, 1, 20),
        (3, 0, 10),
        (3, 0, 11),
        (3, 0, 12),
        (3, 0, 13),
        (3, 0, 14),
        (3, 0, 15),
        (3, 0, 16),
        (3, 0, 17),
        (3, 0, 18),
        (4, 0, 11),
        (4, 0, 12),
        (4, 0, 13),
        (4, 0, 14),
        (4, 0, 15),
        (5, 0, 12),
        (5, 0, 13),
        (16, 0, 0),
        (17, 0, 0),
        (18, 0, 0),
        (19, 0, 0),
        (20, 0, 0),
        (21, 0, 0),
        (22, 0, 0),
        (23, 0, 0),
        (24, 0, 0),
        (25, 0, 0),
        (26, 0, 0),
        (27, 0, 0),
        (28, 0, 0),
    },
    {
        (1, 1, 44),
        (1, 1, 45),
        (2, 1, 43),
        (2, 1, 44),
        (2, 4, 42),
        (3, 1, 42),
        (3, 1, 43),
        (4, 0, 42),
        (4, 1, 41),
        (4, 1, 42),
        (5, 0, 41),
        (5, 1, 40),
        (5, 1, 41),
        (5, 2, 41),
        (6, 0, 40),
        (6, 0, 41),
        (6, 1, 40),
        (7, 0, 39),
        (7, 0, 40),
        (7, 1, 39),
        (7, 1, 40),
        (8, 0, 39),
        (8, 0, 40),
        (8, 1, 39),
        (9, 0, 38),
        (9, 0, 39),
        (9, 1, 38),
        (10, 0, 38),
        (11, 0, 37),
        (11, 1, 37),
    },
    {(17, 3, 84), (45, 1, 75)},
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
    if part == "jet":
        return [(1, 0)]
    return dict(partition())[part]


def grid_checks():
    direct = far_x.check_grid(TINY)
    for k, (part, active) in enumerate(partition()):
        assert part == "low" + str(k)
        split = REFINE[k] if k < len(REFINE) else set()
        assert not set(active) & split and direct == set(active) | split
        direct = set(children(split))
        assert len(direct) == 16 * len(split)
        assert {(a // 4, b // 2, c // 2) for a, b, c in direct} == split
        assert all(
            0 <= a < 8 * 4**k and 0 <= b < 32 * 2**k and 0 <= c < 32 * 2**k
            for a, b, c in active
        )
    assert not direct
    print("PASS rational grid and subdivisions")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    choices = ["jet"] + [part for part, rows in partition()]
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
            cpp.write_text(scalar() if part == "jet" else source(int(part[-1])))
            if not args.source:
                compile_cpp(cpp, folder / part)
        if args.source:
            return

        def attempt(job):
            part, key = job
            res = run([folder / part, *map(str, key)], text=True, stdout=-1)
            if res.returncode or res.stdout.split()[: 1 + len(key)] != [
                "PASS",
                *map(str, key),
            ]:
                raise RuntimeError(
                    f"Unresolved {job}, exit {res.returncode}\n{res.stdout}"
                )
            return part + " " + res.stdout.strip()

        def priority(job):
            if job[0] == "jet":
                return (-10, 0)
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
