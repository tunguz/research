"""The 1/16 to 1/8 band in NINTH_BAND.md (Clang C++20)."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import large_x
import wider_x


def margins():
    low = Q(13, 32)
    high = Q(7, 16)

    def A(m):
        return 2 * m**3 * (1 - m)

    def K(m):
        return A(m) * 4 * (1 - m) * (1 - 2 * m)

    assert large_x.exp_bounds(9 * (3 * high - 1))[0] > 16
    assert Q(".02649") < K(high) < K(low) < Q(".03546")
    assert Q(".00497") < A(low) / 16 < A(high) / 8 < Q(".0118")
    assert 2 * (1 - high) * (1 - 2 * high) * 8 == Q(9, 8)
    assert 2 * (1 - low) * (1 - 2 * low) * 16 == Q(57, 16)
    assert Q(".00497") / Q(1, 4) > Q(9, 64) ** 2
    assert 8 * high * (1 - high) == Q(63, 32)
    assert Q(3, 5) ** 4 > Q(1, 8)
    assert 2 * A(high) * Q(3, 5) / (2 + Q(9, 8)) < Q(22, 64) ** 3
    assert Q(".00497") / Q(22, 64) ** 2 > Q(1, 32)
    assert Q(57, 16) * Q(22, 64) < Q(10, 8)
    print("PASS axis and angular margins")


def band_solver():
    s = wider_x.refined_solver()
    if (
        sha256(s.encode()).hexdigest()
        != "fc7277d10c68b6baa59118dba4d736b7fba53dab5eabc18691278092bcf16416"
    ):
        raise ValueError("Parent solver changed")

    def sub(x, y, k=1):
        nonlocal s
        if s.count(x) != k:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub("struct Shear {", "struct Shear {\n  I before;")
    sub("sh = {alpha, beta, L.x, J.x};", "sh = {P,alpha,beta,L.x,J.x};")
    sub(
        "P.hi()<originalP.lo()",
        "((sh.a||sh.b) && (P.hi()<sh.before.lo() || P.lo()>sh.before.hi())) || P.hi()<originalP.lo()",
    )
    sub(
        "P.hi() < .00390625 || P.lo() > .125 || K.lo() > .043896",
        "P.hi()<.03125 || P.lo()>2.75 || K.lo()>.03546 || K.hi()<.02649 || (D-1.125*G).hi()<0 || (D-3.5625*G).lo()>0",
    )
    sub(
        "(G * G * P).lo() > .017578125 || (G * G * P).hi() < .000625",
        "(G*G*P).lo()>.0118 || (G*G*P).hi()<.00497",
    )
    sub("double l=.375,r=.5;", "double l=.40625,r=.4375;")
    sub(
        "t.lo() > .28125 || t.hi() < .0078125 ||\n        (4*P-2*r*(1-r)).lo()>0",
        "t.lo()>.125 || t.hi()<.0625",
    )
    i = s.index("      bool bridge=G.x>.3125;")
    j = s.index("      if (test(a, Pars", i)
    s = (
        s[:i]
        + """      I q=root(root(t));
      if((2*(1-G*q)*(A*q-G*G*G)-D*G*G).hi()<0 ||
         (V-9*z).hi()<0 ||
         ((6*G-4)*G*P+P*P+2*G*D).hi()<0 ||
         (2*(1-G*q)*(P-G*q*q*q)-D*q*q*q).hi()<0 ||
         ((q-G).lo()>0 && (2*(q-G)*(P*q*q*q-G)-D*q).lo()>0)){
          ++cut;return true;
      }
"""
        + s[j:]
    )
    sub(
        "n<0 || n>15 || i<24 || i>47 || j<0 || j>=20",
        "n<1 || n>87 || i<2 || i>21 || j<0 || j>=10",
    )
    sub("I((n+.5)/128,1./256)", "I((n+.5)/32,1./64)", 2)
    sub("double d=1./128;", "double d=1./64;")
    sub("I((j+.5)/16,1./32)", "I((j+.5)/8,1./16)")
    sub("++restarts > 250000", "++restarts > 18000")
    return s


def refined_solver():
    s = band_solver()

    def sub(x, y, k=1):
        nonlocal s
        if s.count(x) != k:
            raise ValueError((x, s.count(x)))
        s = s.replace(x, y)

    sub(
        "n<1 || n>87 || i<2 || i>21 || j<0 || j>=10",
        "n<4 || n>351 || i<4 || i>43 || j<0 || j>=20",
    )
    sub("I((n+.5)/32,1./64)", "I((n+.5)/128,1./256)", 2)
    sub("double d=1./64;", "double d=1./128;")
    sub("I((j+.5)/8,1./16)", "I((j+.5)/16,1./32)")
    sub("++restarts > 18000", "++restarts > 220000")
    return s


def basic_jobs():
    return [
        (n, i, j)
        for n in range(1, 8)
        for i in range(9, 22)
        for j in range(10)
        if (n + 1) * (i + 1) ** 2 * 100000 >= 497 * 32 * 64**2
        and n * i**2 * 10000 <= 118 * 32 * 64**2
        and 2 * (n + 1) * (i + 1) * (j + 1) * 100000 >= 2649 * 32 * 64 * 8
        and 2 * n * i * j * 100000 <= 3546 * 32 * 64 * 8
        and (j + 1) * 64 * 8 >= 9 * i * 8
        and j * 64 * 16 <= 57 * (i + 1) * 8
    ]


REFINE = {(5, 12, 3), (6, 11, 3), (6, 12, 3), (7, 10, 2), (7, 10, 3), (7, 11, 2)}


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
        P, G, D = p + Q(1, 32), g + Q(1, 64), d + Q(1, 8)
        return (
            g * g * p <= Q(".0118")
            and G * G * P >= Q(".00497")
            and 2 * g * p * d <= Q(".03546")
            and 2 * G * P * D >= Q(".02649")
            and d <= Q(57, 16) * G
            and D >= Q(9, 8) * g
        )

    full = {
        (n, i, j)
        for n in range(1, 8)
        for i in range(9, 22)
        for j in range(10)
        if possible(n, i, j)
    }
    assert set(basic_jobs()) == full and len(full) == 171
    band = set(jobs("band"))
    assert band.isdisjoint(REFINE) and band | REFINE == full
    refined = set(jobs("refined"))
    assert len(refined) == 16 * len(REFINE)
    assert {(a // 4, b // 2, k // 2) for a, b, k in refined} == REFINE
    assert Q(4, 128) == Q(1, 32) and Q(2, 128) == Q(1, 64) and Q(2, 16) == Q(1, 8)
    print("PASS exact grid and subdivision")


def audit(rows, parts):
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


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    choices = ["band", "refined"]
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
        audit(args.audit.read_text().splitlines(), parts)
        return
    with TemporaryDirectory(prefix="pc3461-ninth-") as tmp:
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
        audit(rows, parts)
        if args.record:
            with args.record.open("x") as f:
                f.write("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
