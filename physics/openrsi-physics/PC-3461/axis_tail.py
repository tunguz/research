"""Large initial X in the angular and volume ranges of AXIS_TAIL.md."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import axis_slice
import large_x
from ten_x import audit


def margins():
    def A(m):
        return 2 * m**3 * (1 - m)

    def K(m):
        return 4 * A(m) * (1 - m) * (1 - 2 * m)

    def ratio(m):
        return 2 * (1 - m) * (1 - 2 * m)

    def exp(x):
        # The Taylor bound accepts arguments up to 4.
        a, b = large_x.exp_bounds(x / 2)
        return a * a, b * b

    a, b, c, d, e = [Q(i, 1024) for i in (449, 462, 484, 491, 507)]
    assert [a, b, c, d, e] == list(
        map(Q, [".4384765625", ".451171875", ".47265625", ".4794921875", ".4951171875"])
    )
    assert exp(10 * (3 * b - 1))[0] > Q(100, 3)
    assert exp(10 * (3 * c - 1))[0] > 64
    assert exp(10 * (3 * e - 1))[0] > 128
    assert exp(11 * (3 * d - 1))[1] < 128
    assert exp(Q(11, 2))[1] < 250
    assert Q(1, 250) > Q(81, 2**32) > Q(1, 2**48)
    assert Q(1, 2) / Q(3, 2) ** 2 == Q(2, 9) < Q(".223") < Q(8, 32)
    assert Q(1, 250) > Q(".003")
    # Upper and lower. B bounds, K bounds, D/g bounds and the grid.
    for low, high, t0, t1, B0, B1, K0, K1, r, R, g0, g1, D0, D1, P0 in [
        (
            b,
            c,
            Q(1, 64),
            Q(".03"),
            ".00157",
            ".0034",
            ".0128",
            ".02162",
            Q(15, 8),
            7,
            5,
            25,
            1,
            17,
            ".01",
        ),
        (
            a,
            e,
            Q(1, 128),
            Q(1, 64),
            ".00073",
            ".00192",
            ".0024",
            ".0262",
            Q(5, 8),
            18,
            3,
            30,
            0,
            34,
            ".003",
        ),
    ]:
        assert Q(B0) < A(low) * t0 < A(high) * t1 < Q(B1)
        assert Q(K0) < K(high) < K(low) < Q(K1)
        assert r < ratio(high) / t1 < ratio(low) / t0 < R
        assert 2 * A(high) / (2 + r) < Q(g1, 64) ** 3
        assert 2 * A(high) * R**3 / (2 + R) < Q(D1, 8) ** 3
        assert Q(B0) / Q(g1, 64) ** 2 > Q(P0)
        assert Q(B0) / Q(".223") > Q(g0, 64) ** 2
        assert r * Q(g0, 64) > Q(D0, 8)
    # End.
    assert A(d) / 250 > Q(".00045") and A(Q(1, 2)) / 128 < Q(".001")
    assert K(d) < Q(".00981")
    assert 4 * (1 - d) * exp(Q(9, 2))[1] / 33 < 6
    assert 4 * Q(".00045") == Q(".0018") and Q(".00045") / Q(".223") > Q(2, 64) ** 2
    print("PASS exact margins")


def parent_source(part):
    tag = part.split("_")[0]
    s = axis_slice.band_solver()
    if (
        sha256(s.encode()).hexdigest()
        != "f44cf60f68e78ad0f75f6021e34330409dc74c6db3c2f94ad002188d6aa94102"
    ):
        raise ValueError("Parent solver changed")

    def sub(x, y, k=1):
        nonlocal s
        if s.count(x) != k:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    if tag == "upper":
        cuts = "P.hi()<.01 || P.lo()>.223 || K.lo()>.02162 || K.hi()<.0128 || (D-7*G).lo()>0 || (D-1.875*G).hi()<0"
        volume = "(G*G*P).lo()>.0034 || (G*G*P).hi()<.00157"
        angular = "double l=.451171875,r=.47265625;"
        limits = "t.lo()>.03 || t.hi()<.015625"
    elif tag == "lower":
        cuts = "P.hi()<.003 || P.lo()>.223 || K.lo()>.0262 || K.hi()<.0024 || (D-18*G).lo()>0 || (D-.625*G).hi()<0"
        volume = "(G*G*P).lo()>.00192 || (G*G*P).hi()<.00073"
        angular = "double l=.4384765625,r=.4951171875;"
        limits = "t.lo()>.015625 || t.hi()<.0078125"
    elif tag == "end":
        cuts = "P.hi()<.0018 || P.lo()>.223 || K.lo()>.00981 || (D-6*G).lo()>0"
        volume = "(G*G*P).lo()>.001 || (G*G*P).hi()<.00045"
        angular = "double l=.4794921875,r=.5;"
        limits = "t.lo()>.0078125 || t.hi()<.004"
        sub("(V-10*z).hi()<0", "(V-10*z).hi()<0 || (V-11*z).lo()>0")
    else:
        raise ValueError(part)

    sub(
        "P.hi()<.01 || P.lo()>.223 || K.lo()>.0262 || K.hi()<.0216 || (D-9*G).lo()>0 || (D-2.375*G).hi()<0",
        cuts,
    )
    sub("(G*G*P).lo()>.0044 || (G*G*P).hi()<.00147", volume)
    sub("double l=.4384765625,r=.451171875;", angular)
    sub("t.lo()>.043 || t.hi()<.015625", limits)
    if part.endswith("_refined"):
        indices = (
            "n<0 || n>31 || i<4 || i>63 || j<0 || j>=48"
            if tag == "end"
            else "n<0 || n>31 || i<6 || i>59 || j<0 || j>=68"
        )
        sub("I((n+.5)/32,1./64)", "I((n+.5)/128,1./256)", 2)
        sub("double d=1./64;", "double d=1./128;")
        sub("I((j+.5)/8,1./16)", "I((j+.5)/16,1./32)")
        sub("++restarts > 12500", "++restarts > 220000")
    else:
        indices = (
            "n<0 || n>7 || i<2 || i>31 || j<0 || j>=24"
            if tag == "end"
            else "n<0 || n>7 || i<3 || i>29 || j<0 || j>=34"
        )
        sub("++restarts > 12500", "++restarts > 12000")
    sub("n<0 || n>7 || i<5 || i>23 || j<1 || j>=20", indices)
    return s


# First four integer endpoints in units of 10^-5. The last pair uses eighths.
GRID = {
    "upper": (range(5, 25), range(1, 17), 157, 340, 1280, 2162, 15, 56),
    "lower": (range(3, 30), range(34), 73, 192, 240, 2620, 5, 144),
    "end": (range(2, 32), range(24), 45, 100, 0, 981, 0, 48),
}


def basic_jobs(tag):
    gs, ds, b, B, k, K, d, D = GRID[tag]
    return [
        (n, i, j)
        for n in range(8)
        for i in gs
        for j in ds
        if (n + 1) * (i + 1) ** 2 * 100000 >= b * 32 * 64**2
        and n * i**2 * 100000 <= B * 32 * 64**2
        and 2 * (n + 1) * (i + 1) * (j + 1) * 100000 >= k * 32 * 64 * 8
        and 2 * n * i * j * 100000 <= K * 32 * 64 * 8
        and j * 64 * 8 <= D * (i + 1) * 8
        and (j + 1) * 64 * 8 >= d * i * 8
    ]


def parent_jobs(part):
    tag = part.split("_")[0]
    if tag == part:
        return [u for u in basic_jobs(tag) if u not in REFINE[tag]]
    return [
        (4 * n + a, 2 * i + b, 2 * j + c)
        for n, i, j in sorted(REFINE[tag])
        for a in range(4)
        for b in range(2)
        for c in range(2)
    ]


def parent_grid_checks():
    for tag, expected in [("upper", 340), ("lower", 1139), ("end", 531)]:
        gs, ds, b, B, k, K, d, D = GRID[tag]
        full = set()
        for n in range(8):
            for i in gs:
                for j in ds:
                    p, g, y = Q(n, 32), Q(i, 64), Q(j, 8)
                    P, G, Y = Q(n + 1, 32), Q(i + 1, 64), Q(j + 1, 8)
                    if (
                        g * g * p <= Q(B, 100000)
                        and G * G * P >= Q(b, 100000)
                        and 2 * g * p * y <= Q(K, 100000)
                        and 2 * G * P * Y >= Q(k, 100000)
                        and y / G <= Q(D, 8)
                        and Y / g >= Q(d, 8)
                    ):
                        full.add((n, i, j))
        assert set(basic_jobs(tag)) == full and len(full) == expected
        direct = set(parent_jobs(tag))
        assert direct.isdisjoint(REFINE[tag]) and direct | REFINE[tag] == full
        refined = set(parent_jobs(tag + "_refined"))
        assert len(refined) == 16 * len(REFINE[tag])
        assert {(a // 4, b // 2, c // 2) for a, b, c in refined} == REFINE[tag]
    assert Q(4, 128) == Q(1, 32) and Q(2, 128) == Q(1, 64) and Q(2, 16) == Q(1, 8)
    print("PASS rational grid and subdivisions")


REFINE = {
    "upper": {
        (3, 7, 4),
        (3, 8, 4),
        (3, 9, 4),
        (3, 10, 4),
        (4, 6, 4),
        (4, 7, 4),
        (4, 8, 4),
        (5, 6, 3),
        (5, 6, 4),
        (5, 7, 3),
        (5, 7, 4),
        (6, 5, 3),
        (6, 6, 3),
        (6, 7, 3),
        (7, 6, 3),
    },
    "lower": {
        (2, 7, 5),
        (2, 8, 5),
        (3, 5, 5),
        (3, 6, 4),
        (3, 6, 5),
        (3, 7, 4),
        (4, 4, 4),
        (4, 5, 4),
        (4, 6, 4),
        (5, 4, 4),
        (5, 5, 3),
        (5, 5, 4),
        (5, 6, 4),
        (6, 4, 3),
        (6, 4, 4),
        (6, 5, 3),
        (7, 4, 3),
        (7, 5, 3),
    },
    "end": {
        (0, 15, 6),
        (0, 16, 5),
        (0, 16, 6),
        (0, 17, 5),
        (0, 17, 6),
        (0, 18, 0),
        (0, 18, 1),
        (0, 18, 2),
        (0, 18, 3),
        (0, 18, 4),
        (0, 18, 5),
        (0, 18, 6),
        (0, 18, 7),
        (0, 18, 8),
        (0, 18, 9),
        (0, 18, 10),
        (0, 18, 11),
        (0, 18, 12),
        (0, 18, 13),
        (0, 19, 0),
        (0, 19, 1),
        (0, 19, 2),
        (0, 19, 3),
        (0, 19, 4),
        (0, 19, 5),
        (0, 19, 6),
        (0, 19, 7),
        (0, 19, 8),
        (0, 19, 9),
        (0, 19, 10),
        (0, 19, 11),
        (0, 19, 12),
        (0, 19, 13),
        (0, 22, 2),
        (0, 22, 3),
        (0, 22, 4),
        (0, 22, 5),
        (0, 22, 6),
        (0, 22, 7),
        (0, 22, 8),
        (0, 22, 9),
        (0, 22, 10),
        (0, 22, 11),
        (0, 22, 12),
        (0, 22, 13),
        (0, 22, 14),
        (0, 22, 15),
        (0, 22, 16),
        (0, 23, 0),
        (0, 23, 1),
        (0, 23, 2),
        (0, 23, 3),
        (0, 23, 4),
        (0, 23, 5),
        (0, 23, 6),
        (0, 23, 7),
        (0, 23, 8),
        (0, 23, 9),
        (0, 23, 10),
        (0, 23, 11),
        (0, 23, 12),
        (0, 23, 13),
        (0, 23, 14),
        (0, 23, 15),
        (0, 23, 16),
        (0, 23, 17),
        (0, 24, 0),
        (0, 24, 1),
        (0, 24, 2),
        (0, 24, 3),
        (0, 24, 4),
        (0, 24, 5),
        (0, 24, 6),
        (0, 24, 7),
        (0, 24, 8),
        (0, 24, 9),
        (0, 24, 10),
        (0, 24, 11),
        (0, 24, 12),
        (0, 24, 13),
        (0, 24, 14),
        (0, 24, 15),
        (0, 24, 16),
        (0, 24, 17),
        (0, 24, 18),
        (0, 25, 0),
        (0, 25, 1),
        (0, 25, 2),
        (0, 25, 3),
        (0, 25, 4),
        (0, 25, 5),
        (0, 25, 6),
        (0, 25, 7),
        (0, 25, 8),
        (0, 25, 9),
        (0, 25, 10),
        (0, 25, 11),
        (0, 25, 12),
        (0, 25, 13),
        (0, 25, 14),
        (0, 25, 15),
        (0, 25, 16),
        (0, 25, 17),
        (0, 25, 18),
        (0, 25, 19),
        (0, 26, 0),
        (0, 26, 1),
        (0, 26, 2),
        (0, 26, 3),
        (0, 26, 4),
        (0, 26, 5),
        (0, 26, 6),
        (0, 26, 7),
        (0, 26, 8),
        (0, 26, 9),
        (0, 26, 10),
        (0, 26, 11),
        (0, 26, 12),
        (0, 26, 13),
        (0, 26, 14),
        (0, 26, 15),
        (0, 26, 16),
        (0, 26, 17),
        (0, 26, 18),
        (0, 26, 19),
        (0, 27, 0),
        (0, 27, 1),
        (0, 27, 2),
        (0, 27, 3),
        (0, 27, 4),
        (0, 27, 5),
        (0, 27, 6),
        (0, 27, 7),
        (0, 27, 8),
        (0, 27, 9),
        (0, 27, 10),
        (0, 27, 11),
        (0, 27, 12),
        (0, 27, 13),
        (0, 27, 14),
        (0, 27, 15),
        (0, 27, 16),
        (0, 27, 17),
        (0, 27, 18),
        (0, 27, 19),
        (0, 27, 20),
        (0, 28, 0),
        (0, 28, 1),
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
    },
}


DETAIL = {
    "upper_refined": {(15, 15, 9), (18, 16, 8), (28, 12, 7)},
    "lower_refined": {
        (18, 9, 9),
        (25, 8, 7),
        (18, 10, 9),
        (18, 11, 9),
        (26, 8, 7),
        (24, 8, 8),
        (25, 8, 8),
        (17, 10, 9),
        (25, 9, 7),
    },
}


def subgrid_solver(part):
    s = parent_source(part)

    def replace(old, new, count=1):
        nonlocal s
        if s.count(old) != count:
            raise ValueError((old, s.count(old)))
        s = s.replace(old, new)

    replace(
        "n<0 || n>31 || i<6 || i>59 || j<0 || j>=68",
        "n<0 || n>127 || i<12 || i>119 || j<0 || j>=136",
    )
    replace("I((n+.5)/128,1./256)", "I((n+.5)/512,1./1024)", 2)
    replace("double d=1./128;", "double d=1./256;")
    replace("I((j+.5)/16,1./32)", "I((j+.5)/32,1./64)")
    return s


def source(part):
    if part.endswith("_detail"):
        return subgrid_solver(part.replace("_detail", "_refined"))
    return parent_source(part)


def jobs(part):
    if part.endswith("_detail"):
        return [
            (4 * n + a, 2 * i + b, 2 * j + c)
            for n, i, j in sorted(DETAIL[part.replace("_detail", "_refined")])
            for a in range(4)
            for b in range(2)
            for c in range(2)
        ]
    return [key for key in parent_jobs(part) if key not in DETAIL.get(part, ())]


def grid_checks():
    parent_grid_checks()
    for part, parents in DETAIL.items():
        assert parents <= set(parent_jobs(part))
        direct = set(jobs(part))
        assert direct.isdisjoint(parents) and direct | parents == set(parent_jobs(part))
        children = set(jobs(part.replace("_refined", "_detail")))
        assert len(children) == 16 * len(parents)
        assert {(a // 4, b // 2, c // 2) for a, b, c in children} == parents
    assert Q(4, 512) == Q(1, 128) and Q(2, 256) == Q(1, 128) and Q(2, 32) == Q(1, 16)
    print("PASS extra subdivision")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    choices = [
        "upper",
        "upper_refined",
        "upper_detail",
        "lower",
        "lower_refined",
        "lower_detail",
        "end",
        "end_refined",
    ]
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
    with TemporaryDirectory(prefix="pc3461-axis-tail-") as tmp:
        folder = Path(tmp)
        if args.source:
            args.source.mkdir()
        for part in parts:
            cpp = (args.source or folder) / (part + ".cpp")
            cpp.write_text(source(part))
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
            return (not part.endswith("_refined"), abs(n - 18), abs(i - 15), abs(j - 8))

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
