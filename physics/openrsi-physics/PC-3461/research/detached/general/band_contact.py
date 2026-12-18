"""Replay the lower-side exclusion and geometric bounds in band_contact.md."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import core_graph
from halfline_vertex import compile_cpp, section, sub


def source():
    # Use only necessary conditions on stable *states*. A neighboring stable
    # point need not satisfy any of the exclusions that rely on XF <= 0.
    s = core_graph.source()
    s = sub(
        s,
        "D.hi()<1./512 || D.lo()>1 || P.hi()<1./512",
        "D.hi()<.109375 || D.lo()>.875 || P.hi()<.1796875",
    )
    s = sub(s, "g.hi()<1./512 || (3*g).lo()>1", "g.hi()<1./256")
    s = section(s, "  if(usable){\n   int j=max", "  I u=m.hi(), cap=", "")
    s = section(s, "  I dK = 2*g*(D+2*(1-g)*P);", "  auto q=seed(g,P,s,28", "")
    s = section(
        s, "    try {\n      if (usable && cone", "    if (maximum(q.r) > .15", ""
    )
    s = sub(s, "cells>400000", "cells>180000")
    s = sub(
        s, "min(5*h,max(.045*h,.32*abs(s.x)))", "min(1.5*h,max(.04*h,.115*abs(s.x)))"
    )
    s = sub(s, "constexpr double q=1./32;", "constexpr double q=1./512;")
    s = sub(
        s,
        "ok=cover(g,P,I(-2.-q/2,2.-q/2))&&cover(g,P,I(2.+q/2,2.-q/2));",
        "ok=cover(g,P,I(-.015625-q/2,.015625-q/2));",
    )
    if (
        sha256(s.encode()).hexdigest()
        != "6ef5f4b7edd335b0ba058ded566b2e952b38f0d2e1543d9de95380e2b7ae0c3a"
    ):
        raise RuntimeError("Review changes to the state solver")
    return s


def refined(corner):
    # The near strip is needed only where the shorter geodesics can go.
    s = sub(source(), "I(-.015625-q/2,.015625-q/2)", "I(-5*q/8,3*q/8)")
    s = sub(s, "g.hi()<1./256", "g.hi()<31./1024 || g.lo()>171./512")
    s = sub(s, "P.hi()<.1796875", "P.hi()<.2421875 || (P-g).hi()<.025")
    s = sub(
        s, "min(1.5*h,max(.04*h,.115*abs(s.x)))", "min(.4*h,max(.016*h,.045*abs(s.x)))"
    )
    if corner:
        s = sub(s, "I(-5*q/8,3*q/8)", "I(-21*q/32,11*q/32)")
    digest = (
        "39c88429c036f79d6597d26e0d693633f2fe3773c486b48b54141a0571f9bf64"
        if corner
        else "dd6209004b277e08ae01f146e6bd480b08344bd279e6621f8c70f83f2064e02c"
    )
    if sha256(s.encode()).hexdigest() != digest:
        raise RuntimeError("Review changes to the refined guard")
    return s


def verify_tiles():
    grid = [
        tuple(map(Q, row.strip("{},").split(",")))
        for row in core_graph.TABLE.splitlines()
    ]
    assert len(grid) == 132
    assert all(
        len(row) == 6 and all((v * 65536).denominator == 1 for v in row) for row in grid
    )
    u = Q(1, 32)
    for n, (a, b, c, h, k, l) in enumerate(grid):
        i, j = divmod(n, 12)
        if 2 <= j <= 7:
            assert c + abs(k) * u / 2 + 2 * abs(l) * u <= -Q(".28")
            assert c - abs(k) * u / 2 - 2 * abs(l) * u >= -Q("2.52")
        if not 3 <= j <= 7:
            continue
        assert abs(b) + abs(h) * u + abs(k) * u <= Q("1.01")
        if i:
            # Difference across a g boundary at the same local pressure y.
            A, B, C, H, K, L = grid[n - 12]
            d = a - A - (b + B) * u / 2 + (h - H) * u * u / 4
            e = c - C - (k + K) * u / 2
            assert abs(d) + abs(e) * u + abs(l - L) * u * u <= Q(".00037")
        # Current minus previous pressure tile. A positive value is a loss
        # in f when varying from the higher pressure to the lower.
        A, B, C, H, K, L = grid[n - 1]
        d = a - A - u * (c + C) + u * u * (l - L)
        e = b - B - u * (k + K)
        assert d + abs(e) * u / 2 + max(h - H, 0) * u * u / 4 <= Q(".00001")
        assert abs(d) + abs(e) * u / 2 + abs(h - H) * u * u / 4 <= Q(".00154")


def verify_path(h, A, B):
    # Along the unit geodesic, |normal curvature| <= A+B*t.
    delta = A * h + B * h * h / 2
    error = A * h * h / 2 + B * h**3 / 6
    assert delta <= Q(".245") and error <= Q(".00024")
    drift = error / (6 - 3 * error)
    assert Q(1, 32) - drift > Q(31, 1024)
    assert Q(1, 3) + drift < Q(171, 512) and drift < Q(1, 32)
    assert delta + 2 * drift < Q(1, 4)
    assert (Q(4, 9) ** 2) * 5 < 1 and (1 + Q(4, 3) ** 2) * Q(3, 5) ** 2 == 1
    assert Q(4, 3) * Q(3, 5) == Q(4, 5)
    assert delta < Q(4, 9) < Q(4, 5)
    assert delta - 2 * (Q(4, 9) - delta) < 0
    p_min = Q(4, 9) * h - error
    p_max = Q(3, 5) * h + error
    d_min = Q(4, 5) * h - error
    d_max = h + error
    assert p_max < Q(1, 16)
    assert Q(3, 16) - p_max > Q(23, 128)
    assert Q(1, 8) - d_max > Q(7, 64)
    assert Q(23, 128) + Q(7, 64) > Q(1, 4)
    lower = d_min + Q(".28") * p_min - Q("1.01") * drift - Q(".00038")
    upper = d_max + Q("2.52") * p_max + Q("1.01") * drift + Q(".00191")
    assert lower > Q(9, 8192)
    assert upper + Q(1, 2048) < Q(1, 32)
    # At the first row violation, including a first violation at zero.
    assert Q(1, 2048) + Q("1.01") * drift + Q(".00038") < Q(1, 1024)
    assert Q(1, 4) - p_max > Q(31, 128)
    assert Q(1, 32) - p_max - drift > Q(1, 40)
    assert Q(17, 128) - d_max > Q(1, 8)
    print(
        "PASS",
        h,
        A,
        B,
        "lower margin",
        float(lower - Q(9, 8192)),
        "upper margin",
        float(Q(1, 32) - upper - Q(1, 2048)),
        flush=True,
    )


def check(exe, key):
    res = run([exe, *map(str, key), "0"], capture_output=True, text=True)
    if res.returncode:
        raise RuntimeError((key, res.stdout, res.stderr))
    i, j, mode, cells, positive, excluded, steps, depth = map(int, res.stdout.split())
    if (
        (i, j) != key
        or mode != 0
        or positive != 0
        or cells != 2 * excluded - 1
        or cells <= 0
        or min(steps, depth) < 0
    ):
        raise RuntimeError((key, res.stdout))
    return Counter(cells=cells, excluded=excluded, steps=steps), depth


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=3)
    parts = ["outer", "inner", "corner"]
    p.add_argument("--source", nargs="?", const="outer", choices=parts)
    p.add_argument("--part", choices=["algebra", "sample", *parts])
    opt = p.parse_args()
    if not __debug__ or opt.jobs < 1:
        p.error("Enable assertions and use a positive worker count")
    codes = dict(outer=source(), inner=refined(False), corner=refined(True))
    if opt.source:
        print(codes[opt.source], end="")
        return
    verify_tiles()
    verify_path(Q(1, 500), 120, 0)
    verify_path(Q(37, 20000), 0, 140000)
    verify_path(Q(77, 40000), 64, 64000)
    if opt.part == "algebra":
        return
    groups = {
        "outer": [(i, j) for j in range(2, 8) for i in range(11)],
        "inner": [(i, j) for j in range(3, 8) for i in range(11) if (i, j) != (0, 3)],
        "corner": [(0, 3)],
    }
    assert set(groups["inner"] + groups["corner"]) == {
        k for k in groups["outer"] if k[1] >= 3
    }
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(opt.jobs) as pool:
        for name, keys in groups.items():
            if opt.part == "sample":
                keys = {
                    "outer": [(0, 2), (3, 2), (10, 7)],
                    "inner": [(0, 4), (10, 7)],
                    "corner": [(0, 3)],
                }[name]
            elif opt.part and opt.part != name:
                continue
            exe = Path(tmp) / name
            src = exe.with_suffix(".cpp")
            src.write_text(codes[name])
            compile_cpp(src, exe)
            total = Counter()
            depth = 0
            for key, (v, n) in zip(keys, pool.map(lambda t: check(exe, t), keys)):
                total += v
                depth = max(depth, n)
                print(key, dict(v), n, flush=True)
            print("PASS", name, len(keys), dict(total), depth)


if __name__ == "__main__":
    main()
