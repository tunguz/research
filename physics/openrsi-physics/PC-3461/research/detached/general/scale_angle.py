"""Continuous four-direction exclusion in the interior, see scale_angle.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import core_graph
import finite_angle
from halfline_vertex import compile_cpp, sub

LAST = 8
HASH = {
    "B": "c5ae0a15ee9cfff4e08eee92ab0f67fea14f810202b98b50008c4b240b7d5548",
    "W": "599eeb5756085a2529f128c9298addd6051bf6b418b96fb15e94dbf943dba720",
    "Z": "1f4c95f807e53dd74d35aae4669de94452f4d2b4c50f9721b62528525f2438e7",
    "X": "a43099e75bba46770465ef1bc3ee9a339ca1d377b95bfbc3031522bd07ff0873",
}


def source(case):
    s = finite_angle.source()
    # Cover the entire angular interval in each selected warp tile.
    s = sub(s, "(g0>1./16 && kv.lo()>7./512)", "false")
    s = sub(s, "(mode>=11?.62:.65)", ".50")
    s = sub(s, "cells>180000", "cells>400000")
    if case != "B":
        # The two equations use the identical convolution of a and B.
        s = sub(s, "      x[6].prod(a[j][2],a[n-j][5]);", "")
        s = sub(s, "    v[5].add(-3,x[6]);", "    v[5].add(-3,x[4]);")
        s = sub(
            s,
            "      for(int j=0;j<4;j++)if(usable",
            "      if(late(r,G,L,F,c))for(int j=0;j<4;j++)if(usable",
        )
        s = sub(
            s,
            "bool cone(const Box",
            """bool late(I r,I G,I L,I F,const Pars& c){
  return !( (r.hi()<0 && c.d.lo()<=.50) || G.lo()<.24 || L.lo()<.55 || L.hi()>1.5 || F.lo()>.1);
}
bool cone(const Box""",
        )
        s = sub(s, "max(.02*h", "max(.06*h")
        s = sub(s, " : .25);", " : .375);")
    if case in ("X", "Z"):
        assert s.count("c.d.lo()<=.50") == 2
        s = s.replace("c.d.lo()<=.50", "c.d.lo()<=.30")
        s = sub(s, "cells>400000", "cells>85000")
    if case == "Z":
        assert s.count("c.d.lo()<=.30") == 2
        s = s.replace("c.d.lo()<=.30", "c.d.lo()<=0")
        s = sub(s, "cells>85000", "cells>145000")
    assert sha256(s.encode()).hexdigest() == HASH[case]
    return s


def keys():
    for i in range(2, LAST + 1):
        for j in range(3, 8):
            if i == 2:
                case, split = "B", j in (4, 5)
            elif i < 5 or (i == 5 and j in (3, 4, 7)):
                case, split = "W", j in (4, 5, 6)
            elif (i, j) == (8, 6):
                case, split = "Z", True
            else:
                case, split = "X", j != 3
            for mode in range(1, 17) if split else [0]:
                yield (case, i, j, mode)


def tiles():
    return [
        tuple(map(Q, row.strip("{},").split(",")))
        for row in core_graph.TABLE.splitlines()
    ]


def lower(i, j, kmin, strict, table):
    a, b, c, h, k, l = table[12 * i + j]
    g0, p0 = Q(2 * i + 1, 64), Q(2 * j + 1, 32)
    seen = 0

    def recurse(g, p, r, t, depth):
        nonlocal seen
        seen += 1
        lo, hi = g - r, g + r
        left, right = p - t, p + t
        if (
            hi < Q(312, 10000)
            or lo > Q(3335, 10000)
            or right <= Q(248, 1000)
            or right - lo <= Q(29, 1000)
        ):
            return
        if strict and (
            right <= Q(5, 16)
            or right - lo <= Q(1, 32)
            or (i >= 10 and right <= Q(3, 8))
        ):
            return
        x, y = g - g0, p - p0
        f = a + x * (b + h * x + k * y) + y * (c + l * y)
        e = (
            abs(b + 2 * h * x + k * y) * r
            + abs(c + k * x + 2 * l * y) * t
            + abs(h) * r * r
            + abs(k) * r * t
            + abs(l) * t * t
        )
        d = f - e - (Q(1, 2048) if strict else Q(5, 8192))
        if 2 * lo * left * d > kmin:
            return
        sm = 2 * (1 - lo) * (right - lo) - d
        if sm <= -Q(205, 1000):
            return
        if strict and (i == 7 or i == 10) and sm <= -hi * (1 - hi) / 2:
            return
        if depth >= 38:
            raise RuntimeError(
                (
                    i,
                    j,
                    seen,
                    float(lo),
                    float(left),
                    float(2 * lo * left * d),
                    float(sm),
                )
            )
        if r >= t:
            recurse(g - r / 2, p, r / 2, t, depth + 1)
            recurse(g + r / 2, p, r / 2, t, depth + 1)
        else:
            recurse(g, p - t / 2, r, t / 2, depth + 1)
            recurse(g, p + t / 2, r, t / 2, depth + 1)

    recurse(g0, p0, Q(1, 64), Q(1, 32), 0)
    return seen


def prescribed(table):
    """Exact slope and ratio bounds above the final warp threshold."""
    for i, j in [(9, 5), (9, 6), (9, 7), (10, 6), (10, 7)]:
        a, b, c, h, k, l = table[12 * i + j]
        g0, p0 = Q(2 * i + 1, 64), Q(2 * j + 1, 32)
        lo, hi = Q(i, 32), Q(i + 1, 32)
        L, H = Q(j, 16), Q(j + 1, 16)

        def S(g, p):
            x, y = g - g0, p - p0
            return 2 * (1 - g) * (p - g) - (
                a + x * (b + h * x + k * y) + y * (c + l * y)
            )

        # S decreases in g and increases in P.
        d_g = -2 * (1 + L - 2 * hi) - b + abs(h) / 32 + abs(k) / 32
        d_p = 2 * (1 - hi) - c - abs(k) / 64 - abs(l) / 16
        assert d_g < 0 < d_p
        eps = Q(1, 2048)
        if (i, j) == (9, 5):
            # Along P=g+1/32 the lower pressure endpoint increases in g.
            assert -Q(1, 16) - b - c - abs(h) / 32 - 3 * abs(k) / 64 - abs(l) / 16 > 0
            low = S(lo, L) - eps
        else:
            low = S(hi, L) - eps
        assert low > -Q(191, 1000)
        assert low > -Q(16, 17) * lo * (1 - lo)
        pairs = [(lo, min(H, Q(15, 32)))]
        if (i, j) == (9, 7):
            pairs.append((Q(19, 64), H))
        for g, p in pairs:
            high = S(g, p) + eps
            assert high < Q(139, 1000)
            assert high < Q(2, 3) * g * (1 - g)


def algebra():
    finite_angle.algebra()
    table = tiles()
    assert len(table) == 132 and all(
        (v * 65536).denominator == 1 for row in table for v in row
    )
    prescribed(table)
    for first, target, stronger in [
        (7, Q(147, 4096), Q(77, 2048)),
        (8, Q(317, 8192), Q(161, 4096)),
        (9, Q(21, 512), Q(337, 8192)),
        (10, Q(175, 4096), Q(11, 256)),
    ]:
        counts = []
        for strict, bound in enumerate((target, stronger)):
            counts.append(
                sum(
                    lower(i, j, bound, strict, table)
                    for i in range(first, 11)
                    for j in range(3, 8)
                )
            )
        print(
            "Warp >=",
            Q(first, 32),
            "K >",
            target,
            stronger,
            "rational boxes",
            *counts,
            flush=True
        )


def check_records():
    # This is an integrity check of the work log only. The full replay
    # verifies the proof independently of these counts.
    header, *rows = Path(__file__).with_suffix(".tsv").read_text().splitlines()
    assert header.split() == "case i j mode nodes positive excluded steps depth".split()
    expected = list(keys())
    assert len(expected) == len(rows)
    for row, key in zip(rows, expected):
        case, *fields = row.split()
        i, j, mode, n, p, e, s, d = map(int, fields)
        assert (case, i, j, mode) == key and min(p, e, s, d) >= 0
        assert n == 2 * (p + e) - 1


def replay(exes, work, jobs):
    def run(key):
        case, i, j, mode = key
        stats, depth = finite_angle.check(exes[case], (i, j, mode))
        print(*key, *stats.values(), depth, flush=True)
        return stats, depth

    with ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(run, work))
    for i in sorted({key[1] for key in work}):
        group = [s for k, s in zip(work, results) if k[1] == i]
        print(
            "PASS",
            i,
            len(group),
            sum((v for v, _ in group), Counter()),
            max(n for _, n in group),
        )


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument(
        "--warp", type=int, choices=range(2, LAST + 1), help="single warp index"
    )
    p.add_argument("--source", choices=HASH)
    p.add_argument("--algebra", action="store_true")
    opts = p.parse_args()
    if not __debug__ or opts.jobs < 1:
        p.error("Enable assertions and use a positive job count")
    if opts.source:
        print(source(opts.source), end="")
        return
    algebra()
    check_records()
    work = [k for k in keys() if opts.warp is None or k[1] == opts.warp]
    code = {case: source(case) for case in sorted({k[0] for k in work})}
    if opts.algebra:
        print("PASS rational bounds and solver hashes for", len(work), "roots")
        return
    with TemporaryDirectory() as root:
        exes = {case: Path(root) / case for case in code}
        for case, s in code.items():
            path = exes[case].with_suffix(".cpp")
            path.write_text(s)
            compile_cpp(path, exes[case])
        replay(exes, work, opts.jobs)


if __name__ == "__main__":
    main()
