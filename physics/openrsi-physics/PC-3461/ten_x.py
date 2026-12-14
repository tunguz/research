"""The 9z to 10z band in TEN_X.md (Clang C++20)."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import large_x
import ninth_band


def margins():
    m0 = Q(27, 64)

    def A(m):
        return 2 * m**3 * (1 - m)

    def K(m):
        return 4 * A(m) * (1 - m) * (1 - 2 * m)

    # The inherited Taylor margin routine takes arguments up to 4.
    assert large_x.exp_bounds(Q(5, 2))[1] ** 2 < 150
    assert Q(1, 150) > Q(81, 2**32) > Q(1, 2**48)
    assert Q(1, 150) > Q(".0066") > Q(".003")
    assert K(m0) < Q(".0314")
    assert K(Q(7, 16)) < Q(".026496")
    assert A(m0) / 150 > Q(".00055")
    assert A(Q(1, 2)) / 16 == Q(".0078125") == Q(1, 128)
    assert Q(1, 3) - Q(5, 16) == Q(1, 48)
    assert 4 * Q(".00055") > Q(".002") > Q(".001")
    assert Q(1, 2) / Q(2) ** 2 == Q(1, 8)
    assert Q(1, 2) / Q(3, 2) ** 2 == Q(2, 9) < Q(".223") < Q(8, 32)
    assert Q(".00055") / Q(".223") > Q(3, 64) ** 2
    assert 4 * (1 - m0) * large_x.exp_bounds(Q(4))[1] / 30 < Q(17, 4)
    assert Q(17, 4) * Q(32, 64) == Q(17, 8)
    print("PASS axis and angular margins")


def band_solver():
    s = ninth_band.band_solver()
    if (
        sha256(s.encode()).hexdigest()
        != "6a49026ad378f1c80c1aa96b7c68212e7364f82dffa6033b3e35f2f47dd8b8e0"
    ):
        raise ValueError("Parent solver changed")

    def sub(x, y, k=1):
        nonlocal s
        if s.count(x) != k:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub(
        "P.hi()<.03125 || P.lo()>2.75 || K.lo()>.03546 || K.hi()<.02649 || (D-1.125*G).hi()<0 || (D-3.5625*G).lo()>0",
        "P.hi()<.002 || P.lo()>.223 || K.lo()>.0314 || (D-4.25*G).lo()>0 || (P.lo()>.125 && K.lo()>.026496)",
    )
    sub(
        "(G*G*P).lo()>.0118 || (G*G*P).hi()<.00497",
        "(G*G*P).lo()>.0078125 || (G*G*P).hi()<.00055",
    )
    sub("double l=.40625,r=.4375;", "double l=.421875,r=.5;")
    sub("t.lo()>.125 || t.hi()<.0625", "t.lo()>.0625 || t.hi()<.0066")
    sub("t.lo() > .003 && P.lo() > .003", "t.lo() > .003 && P.lo() > .001")
    sub("I q=root(root(t));", "I q=root(root(t)),v=root(root(q)),alpha=q*v;")
    sub("2*(1-G*q)*(A*q-G*G*G)-D*G*G", "2*(1-G*alpha)*(A*v-G*G*G)-D*G*G")
    sub("(V-9*z).hi()<0", "(V-9*z).hi()<0 || (V-10*z).lo()>0")
    sub(
        "2*(1-G*q)*(P-G*q*q*q)-D*q*q*q",
        "2*(1-G*alpha)*(P-G*alpha*alpha*alpha)-D*alpha*alpha*alpha",
    )
    sub(
        "n<1 || n>87 || i<2 || i>21 || j<0 || j>=10",
        "n<0 || n>7 || i<3 || i>31 || j<0 || j>=17",
    )
    return s


def refined_solver():
    s = band_solver()

    def sub(x, y, k=1):
        nonlocal s
        if s.count(x) != k:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub(
        "n<0 || n>7 || i<3 || i>31 || j<0 || j>=17",
        "n<0 || n>31 || i<6 || i>63 || j<0 || j>=34",
    )
    sub("I((n+.5)/32,1./64)", "I((n+.5)/128,1./256)", 2)
    sub("double d=1./64;", "double d=1./128;")
    sub("I((j+.5)/8,1./16)", "I((j+.5)/16,1./32)")
    sub("++restarts > 18000", "++restarts > 220000")
    return s


def basic_jobs():
    return [
        (n, i, j)
        for n in range(8)
        for i in range(3, 32)
        for j in range(17)
        if (n + 1) * (i + 1) ** 2 * 100000 >= 55 * 32 * 64**2
        and n * i**2 * 128 <= 32 * 64**2
        and 2 * n * i * j * 10000 <= 314 * 32 * 64 * 8
        and j * 64 * 4 <= 17 * (i + 1) * 8
    ]


REFINE = {
    (2, 13, 4),
    (2, 14, 4),
    (3, 10, 4),
    (3, 11, 4),
    (3, 12, 4),
    (3, 14, 4),
    (4, 8, 4),
    (4, 9, 4),
    (4, 10, 4),
    (5, 8, 3),
    (5, 9, 3),
    (5, 10, 3),
    (6, 7, 3),
    (6, 8, 3),
    (6, 9, 3),
}


def source(part):
    return band_solver() if part == "band" else refined_solver()


def jobs(part):
    if part == "band":
        return [k for k in basic_jobs() if k not in REFINE]
    return [
        (4 * n + a, 2 * i + b, 2 * j + c)
        for n, i, j in sorted(REFINE)
        for a in range(4)
        for b in range(2)
        for c in range(2)
    ]


def grid_checks():
    # Independent of the integer screening in basic_jobs().
    def possible(n, i, j):
        p, g, d = Q(n, 32), Q(i, 64), Q(j, 8)

        P, G = p + Q(1, 32), g + Q(1, 64)
        return (
            g * g * p <= Q(1, 128)
            and G * G * P >= Q(".00055")
            and 2 * g * p * d <= Q(".0314")
            and d <= Q(17, 4) * G
        )

    full = {
        (n, i, j)
        for n in range(8)
        for i in range(3, 32)
        for j in range(17)
        if possible(n, i, j)
    }
    assert set(basic_jobs()) == full and len(full) == 923
    band = set(jobs("band"))
    assert band.isdisjoint(REFINE) and band | REFINE == full
    refined = set(jobs("refined"))
    assert len(refined) == 16 * len(REFINE)
    assert {(a // 4, b // 2, k // 2) for a, b, k in refined} == REFINE
    assert Q(4, 128) == Q(1, 32) and Q(2, 128) == Q(1, 64) and Q(2, 16) == Q(1, 8)
    print("PASS exact grid and subdivision")


def audit(rows, parts, jobs):
    expected = {(part, *job) for part in parts for job in jobs(part)}
    totals = {part: [0] * 8 for part in parts}
    for row in rows:
        part, status, *values = row.split()
        *coords, nodes, germs, steps, transverse, drops, cuts, depth = map(int, values)
        key = (part, *coords)
        if status != "PASS" or key not in expected:
            raise ValueError(row)
        expected.remove(key)
        counts = (1, nodes, germs, steps, transverse, drops, cuts, depth)
        # The axis chart can subdivide before starting an integration
        # if a lower bound on P, g or t remains too small.
        if (
            min(counts) < 0
            or nodes != 2 * (transverse + drops + cuts) - 1
            or not transverse + drops <= germs <= nodes - cuts
            or depth > 55
        ):
            raise ValueError(row)
        for i in range(7):
            totals[part][i] += counts[i]
        totals[part][-1] = max(totals[part][-1], depth)
    if expected:
        raise ValueError("Incomplete grid")
    for part in parts:
        print("PASS", part, *totals[part])


def replay(description, margins, grid_checks, jobs, source):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    choices = ["band", "refined"]
    ap = ArgumentParser(description=description)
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
    with TemporaryDirectory(prefix="pc3461-ten-") as tmp:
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
            return (part == "band", abs(i - 22), abs(j - 5), abs(n - 24))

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
    replay(__doc__, margins, grid_checks, jobs, source)
