"""Replay SIDE_X.md on the low-volume ratio P,g,D chart (Clang C++20)."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import thirteen_x
from ten_x import audit


def margins():
    m = Q(125, 256)
    assert m == Q(".48828125") == Q(500, 1024)
    A = 2 * m**3 * (1 - m)
    K = 4 * A * (1 - m) * (1 - 2 * m)
    eps = Q(1, 2**50)
    assert K < Q(".00572") - eps
    assert Q(1, 768) + eps < Q(".001303")
    assert Q(1, 8 * 768) + eps < Q(".000163")
    assert 2 * A**2 > Q(".028") == 16 * Q(".00175")
    assert Q(".00175") + eps < A**2 / 8
    assert Q(".00175") > Q(".001") + eps
    assert Q(".000163") / Q(".00175") < Q(20, 64) ** 2
    assert Q(".028") / Q(".13") > (Q(".46") + eps) ** 2
    assert Q(".46") - eps > Q(3, 8) > Q(1, 4)
    assert (1 - m) ** 2 / Q(13, 8) ** 2 < Q(".1") < Q(".10001") - eps
    assert Q(".10001") < Q(".13") < Q(".13001") - eps < Q(5, 32)
    assert 4 * Q(1, 8) ** 2 == Q(1, 16)
    print("PASS ratio and volume margins")


def source(level):
    m = min(level, 3)
    s = thirteen_x.source(True, m)
    digests = [
        "3e2ecb4e9a611b7071dd3f39587c8eb115b73b62fbf71406ca6a6d6cff5c08da",
        "a41d9c2058da90b0e40ce54a672e84b8f9e98d750554d91aa1dd6a0ff4a3f637",
        "19007d48e55957a76212814e341fadeb9826531d01e1eb5039ab540f3e6bd160",
        "0ca8e105ac6c9e4da1fb5bb036adc694d20068097f4fea8140dba0e58963fe0d",
    ]
    if sha256(s.encode()).hexdigest() != digests[m]:
        raise ValueError("Parent solver changed")

    def sub(x, y):
        nonlocal s
        if s.count(x) != 1:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub(
        "P.hi()<.0006 || P.lo()>.223 || K.lo()>.0162 || (D-52*G).lo()>0",
        "P.hi()<.00175 || P.lo()>.13001 || K.lo()>.00572 || D.hi()<.46",
    )
    sub("(G*G*P).lo()>.00049 || (G*G*P).hi()<.000158", "(G*G*P).lo()>.000163")
    sub("double l=.46484375,r=.5;", "double l=.48828125,r=.5;")
    sub(
        "t.lo()>.00390625 || t.hi()<.00146",
        "t.lo()>.001303 || (P*D*D-2*A*A).hi()<0 || (P*D*D-4*A*A).lo()>0",
    )
    sub(
        "++restarts > " + str([5000, 7500, 30000, 150000][m]),
        "++restarts > " + str([1800, 6200, 20000, 120000][m]),
    )
    sub("|| i<" + str(2**m) + " || i>=", "|| i<0 || i>=")
    a = s.index("  I T0 = 1 / (1 + D0 /")
    b = s.index("  Box u{};", a)
    s = (
        s[:a]
        + """  I den0=2*G0*(1-h);
  I T0=den0/(D0+den0);
  I chi=(2-T0)/(3+h*(1-T0)/(1-h));
  I hi=1/(-logarithm(I(max(t.hi(),1.e-8))));
  I lo=t.lo()>1.e-8 ? 1/(-logarithm(I(t.lo()))) : I(0.);
  I invV=lo+I(.5,.5)*(hi-lo);
  I S=chi+logarithm(P0/(G0+D0/(2*(1-h))))*invV/3;
"""
        + s[b:]
    )
    a = s.index("    if (t.lo() > .0005")
    b = s.index("      if (test(a, Pars", a)
    s = (
        s[:a]
        + """    if (t.hi()<.25 && P.lo()>.001 && D.lo()>.25) {
      if (((6*G-4)*G*P+P*P+2*G*D).hi()<0) {++cut;return true;}
"""
        + s[b:]
    )
    sub(
        "    I &v = prefer == 0",
        """    if(!sh.a && !sh.b && P.lo()<=.001)prefer=0;
    I &v = prefer == 0""",
    )
    sub("start(j, t, 18, .125, sh)", "start(j, t, 24, .375, sh)")
    if level >= 2:
        import ratio_flow
        import fifteen_small_x

        sub("P.lo()>.13001", "P.lo()>.10001")
        sub("start(j, t, 24, .375, sh)", "start(j, t, 28, .5, sh)")
        s = fifteen_small_x.adjoint(s)
        raw = ratio_flow.source(10)
        if (
            sha256(raw.encode()).hexdigest()
            != "608a18e87909799beb4d566dd2361e412e2c34badb51e0a15722834749112cc7"
        ):
            raise ValueError("Changed incoming solver")
        cone = raw[raw.index("// Early cone") : raw.index("struct Test {")].replace(
            "I W=centered(u,c,2)", "I W=logRatio(l/c.L0)"
        )
        sub("struct Test {", cone + "struct Test {")
        sub("if (cone(u, c)) {", "if (beforeTurn(u,c) || cone(u, c)) {")

    if level == 4:
        sub(
            "n>=512 || i<0 || i>=256 || j<0 || j>=256",
            "n>=2048 || i<0 || i>=512 || j<0 || j>=512",
        )
        sub("u.originalP=I((n+.5)/2048,1./4096)", "u.originalP=I((n+.5)/8192,1./16384)")
        sub("I((n+.5)/2048,1./4096)", "I((n+.5)/8192,1./16384)")
        sub("double d=1./512;", "double d=1./1024;")
        sub("I((j+.5)/64,1./128)", "I((j+.5)/128,1./256)")
        sub("++restarts > 120000", "++restarts > 150000")
        sub("start(j, t, 28, .5, sh)", "start(j, t, 30, .59375, sh)")
        sub(
            "    I &v = prefer == 0",
            """    if ((prefer==2 && J.r<L.r*.25) || (prefer==0 && a.G.r<L.r/64)) prefer=1;
    I &v = prefer == 0""",
        )
    return s


def basic_jobs():
    return [
        (n, i, j)
        for n in range(5)
        for i in range(20)
        for j in range(3, 32)
        if (n + 1) * (j + 1) ** 2 * 1000 >= 28 * 32 * 64
        and n * i**2 * 1000000 <= 163 * 32 * 64**2
        and 2 * n * i * j * 100000 <= 572 * 32 * 64 * 8
        and n * j * j <= 128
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
        (0, 1, 8),
        (0, 1, 9),
        (0, 1, 10),
        (0, 1, 11),
        (0, 1, 12),
        (0, 1, 13),
        (0, 1, 14),
        (0, 2, 8),
        (0, 2, 9),
        (0, 2, 10),
        (0, 2, 11),
        (0, 3, 8),
        (1, 0, 5),
        (1, 0, 6),
        (1, 0, 7),
        (1, 0, 8),
        (1, 0, 9),
        (1, 0, 10),
        (1, 0, 11),
        (1, 1, 6),
        (1, 1, 7),
        (1, 1, 8),
        (1, 1, 9),
        (1, 1, 10),
        (1, 2, 6),
        (1, 2, 7),
        (1, 2, 8),
        (1, 3, 6),
        (1, 3, 7),
        (1, 3, 8),
        (1, 4, 7),
        (2, 0, 5),
        (2, 0, 6),
        (2, 0, 7),
        (2, 1, 5),
        (2, 1, 6),
        (2, 1, 7),
        (2, 2, 5),
        (2, 2, 6),
        (2, 2, 7),
        (2, 3, 6),
        (3, 0, 4),
        (3, 0, 5),
        (3, 0, 6),
        (3, 1, 4),
        (3, 1, 5),
        (3, 1, 6),
        (3, 2, 4),
        (3, 2, 5),
        (3, 2, 6),
        (4, 0, 4),
        (4, 0, 5),
        (4, 1, 4),
        (4, 1, 5),
        (4, 2, 5),
    },
    {
        (0, 0, 33),
        (0, 0, 34),
        (0, 0, 35),
        (0, 0, 36),
        (0, 0, 37),
        (0, 0, 38),
        (0, 0, 39),
        (0, 0, 40),
        (0, 0, 41),
        (0, 0, 42),
        (0, 0, 43),
        (0, 0, 44),
        (0, 0, 45),
        (0, 0, 46),
        (0, 0, 47),
        (0, 0, 48),
        (0, 0, 49),
        (0, 0, 50),
        (0, 0, 51),
        (0, 0, 52),
        (0, 0, 53),
        (0, 0, 54),
        (0, 0, 55),
        (0, 0, 56),
        (0, 0, 57),
        (0, 0, 58),
        (0, 0, 59),
        (0, 0, 60),
        (0, 0, 61),
        (0, 0, 62),
        (0, 0, 63),
        (1, 0, 22),
        (1, 0, 23),
        (1, 0, 24),
        (1, 0, 25),
        (1, 0, 26),
        (1, 0, 27),
        (1, 0, 28),
        (1, 0, 29),
        (1, 0, 30),
        (1, 0, 31),
        (1, 0, 32),
        (1, 0, 33),
        (1, 0, 34),
        (1, 0, 35),
        (1, 0, 36),
        (1, 0, 37),
        (1, 0, 38),
        (1, 0, 39),
        (1, 0, 40),
        (1, 0, 41),
        (1, 0, 42),
        (2, 0, 18),
        (2, 0, 19),
        (2, 0, 20),
        (2, 0, 21),
        (2, 0, 22),
        (2, 0, 23),
        (2, 0, 24),
        (2, 0, 25),
        (2, 0, 26),
        (2, 0, 27),
        (2, 0, 28),
        (2, 0, 29),
        (2, 1, 18),
        (2, 1, 19),
        (2, 1, 20),
        (2, 1, 21),
        (2, 1, 22),
        (2, 1, 23),
        (3, 0, 16),
        (3, 0, 17),
        (3, 0, 18),
        (3, 0, 19),
        (3, 0, 20),
        (3, 0, 21),
        (3, 0, 22),
        (3, 0, 23),
        (3, 0, 24),
        (3, 0, 25),
        (3, 1, 17),
        (3, 1, 18),
        (3, 2, 17),
        (3, 3, 17),
        (4, 0, 15),
        (4, 0, 16),
        (4, 0, 17),
        (4, 0, 18),
        (4, 0, 19),
        (4, 0, 20),
        (4, 0, 21),
        (4, 1, 16),
        (4, 1, 17),
        (4, 2, 16),
        (4, 3, 16),
        (5, 0, 13),
        (5, 0, 14),
        (5, 0, 15),
        (5, 0, 16),
        (5, 0, 17),
        (5, 0, 18),
        (5, 0, 19),
        (5, 1, 15),
        (5, 1, 16),
        (5, 1, 17),
        (5, 2, 16),
        (5, 3, 15),
        (5, 7, 15),
        (6, 0, 13),
        (6, 0, 14),
        (6, 0, 15),
        (6, 0, 16),
        (6, 0, 17),
        (6, 1, 14),
        (6, 1, 15),
        (6, 1, 16),
        (6, 2, 15),
        (6, 3, 14),
        (6, 3, 15),
        (6, 6, 14),
        (7, 0, 12),
        (7, 0, 13),
        (7, 0, 14),
        (7, 0, 15),
        (7, 0, 16),
        (7, 1, 14),
        (7, 1, 15),
        (7, 2, 14),
        (7, 3, 14),
        (7, 4, 14),
        (7, 6, 13),
        (8, 0, 11),
        (8, 0, 12),
        (8, 0, 13),
        (8, 0, 14),
        (8, 0, 15),
        (8, 1, 13),
        (8, 1, 14),
        (8, 2, 14),
        (8, 4, 13),
        (9, 0, 11),
        (9, 0, 12),
        (9, 0, 13),
        (9, 0, 14),
        (9, 1, 13),
        (9, 1, 14),
        (9, 2, 13),
        (9, 3, 13),
        (9, 4, 13),
        (10, 0, 10),
        (10, 0, 11),
        (10, 0, 12),
        (10, 0, 13),
        (10, 1, 12),
        (10, 1, 13),
        (10, 2, 13),
        (11, 0, 10),
        (11, 0, 11),
        (11, 0, 12),
        (11, 0, 13),
        (11, 1, 12),
        (11, 1, 13),
        (11, 2, 12),
        (11, 3, 12),
        (12, 0, 10),
        (12, 0, 11),
        (12, 0, 12),
        (12, 1, 12),
        (12, 2, 12),
        (13, 0, 10),
        (13, 0, 11),
        (13, 0, 12),
        (13, 1, 11),
        (13, 1, 12),
        (13, 2, 11),
        (13, 3, 11),
        (14, 0, 10),
        (14, 0, 11),
        (14, 1, 11),
        (14, 2, 11),
        (14, 3, 11),
        (15, 0, 10),
        (15, 0, 11),
        (15, 1, 11),
        (15, 2, 11),
        (15, 3, 10),
        (16, 0, 10),
        (16, 0, 11),
        (16, 1, 10),
        (16, 2, 10),
    },
    {
        (11, 0, 37),
        (11, 0, 38),
        (11, 1, 37),
        (12, 0, 36),
        (12, 0, 37),
        (12, 1, 36),
        (13, 0, 36),
        (13, 0, 37),
        (13, 1, 36),
        (14, 0, 35),
        (14, 0, 36),
        (15, 0, 35),
        (15, 1, 35),
        (16, 0, 35),
        (16, 3, 34),
        (16, 7, 33),
        (17, 0, 34),
        (17, 0, 35),
        (17, 3, 34),
        (18, 0, 34),
        (18, 3, 33),
        (19, 0, 33),
        (19, 0, 34),
        (19, 3, 33),
        (20, 0, 33),
        (21, 0, 32),
        (21, 0, 33),
        (22, 0, 32),
        (22, 0, 33),
        (22, 6, 31),
        (23, 0, 32),
        (23, 2, 31),
        (23, 6, 31),
        (24, 0, 31),
        (24, 0, 32),
        (24, 2, 31),
        (25, 0, 31),
        (25, 2, 31),
        (27, 2, 30),
        (28, 0, 30),
        (29, 0, 30),
        (32, 1, 29),
        (35, 1, 28),
        (36, 0, 28),
        (37, 0, 28),
        (38, 0, 27),
        (39, 0, 27),
        (39, 5, 26),
        (40, 5, 26),
        (44, 0, 26),
        (44, 5, 25),
        (45, 5, 25),
        (47, 5, 24),
        (50, 0, 24),
        (51, 0, 24),
    },
    {
        (46, 1, 75),
        (47, 1, 74),
        (47, 1, 75),
        (48, 1, 74),
        (49, 1, 74),
        (50, 1, 74),
        (60, 1, 71),
        (74, 0, 68),
        (75, 0, 68),
        (76, 0, 68),
        (77, 0, 68),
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
    for n in range(5):
        p, P = Q(n, 32), Q(n + 1, 32)
        for i in range(20):
            g = Q(i, 64)
            if g * g * p > Q(".000163"):
                continue
            for j in range(3, 32):
                d = Q(j, 8)
                if (
                    2 * g * p * d <= Q(".00572")
                    and p * d * d <= Q(1, 16)
                    and P * Q(j + 1, 8) ** 2 >= Q(".028")
                ):
                    direct.add((n, i, j))
    assert set(basic_jobs()) == direct and len(direct) == 575
    for k, (part, active) in enumerate(partition()):
        assert part == "low" + str(k)
        split = REFINE[k] if k < len(REFINE) else set()
        assert not set(active) & split and direct == set(active) | split
        direct = set(children(split))
        assert len(direct) == 16 * len(split)
        assert {(a // 4, b // 2, c // 2) for a, b, c in direct} == split
        assert all(
            0 <= a < 5 * 4**k and 0 <= b < 20 * 2**k and 3 * 2**k <= c < 32 * 2**k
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
