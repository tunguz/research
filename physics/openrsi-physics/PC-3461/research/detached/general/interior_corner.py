"""Angular calculation on the remaining high-warp pressure interval."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from halfline_interval import compile_cpp, parse, tiles
import slope_upper

FIRST = 348
DEFICIT = Q(1, 16384)
LAST = 1381


def margins():
    def A(m):
        return 2 * m**3 * (1 - m)

    def K(m):
        return 4 * A(m) * (1 - m) * (1 - 2 * m)

    h = Q(11, 32)
    c = 4 * h - 6 * h**2
    v = Q(3, 8)
    assert c > 3 * Q(7, 16) / 2
    assert v**2 * (c - v) > K(Q(97, 256))
    levels = tiles()
    for i in range(90, 97):
        j = min(k for n, k in levels if n == i)
        assert set(k for n, k in levels if n == i) == set(range(j, 32))
        assert A(Q(i + 1, 256)) * j / 32 < Q(1, 24)
    m = Q(90, 256)
    assert A(m) * Q(23, 32) < Q(1, 24)
    assert 2 * m * (1 - m) < v * Q(9, 8) ** 2
    assert K(Q(FIRST, 1024)) > Q(".043889301") - DEFICIT

    m0 = (1 + Q(81, 1024) ** 2) / 3
    h = Q(LAST, 4096)
    assert Q("1373.875") / 4096 < m0
    assert K(h) < Q(".04388929") - Q(1, 65536)
    assert A(h) * Q(59, 64) < Q(27, 64) / 9
    assert 2 * h * (1 - h) < Q(27, 64) * Q(33, 32) ** 2


def source():
    s = slope_upper.source() + "\n"
    s = s.replace(
        "I curv=4*g*(1-g)*press*(press-g)-K;",
        "I jet = K-sq(press)*(4*g-6*sq(g)-press);",
    )
    s = s.replace(
        "(g-m).lo()>0 || curv.hi()<0 || press.lo()>2.75",
        "g.lo()>11./32 || jet.hi()<0 || press.lo()>7./16 || press.hi()<.375",
    )
    s = s.replace("assert(n>=7 && n<=12);", "assert(n>=343 && n<360);")
    s = s.replace(
        "I m(1./3+1.5*ldexp(1.,-n),.5*ldexp(1.,-n)+0x1p-50);",
        "I m((n+.5)/1024,.5/1024);",
    )
    s = s.replace("I t(1-8*ldexp(1.,-n),8*ldexp(1.,-n));", "I t(55./64,9./64);")
    s = s.replace("I(1,8*ldexp(1.,-n))", "I(1.0625,.0625)")
    if (
        sha256(s.encode()).hexdigest()
        != "76f96b715e625562f2dc13ab4563674d2482880283c11c222a751bbc59bb48c5"
    ):
        raise ValueError("Review the angular solver")
    return s


def near_source():
    s = source()
    s = s.replace("g.lo()>11./32", "g.lo()>43./128").replace(
        "press.hi()<.375", "press.hi()<27./64"
    )
    s = s.replace("n>=343 && n<360", "n>=1373 && n<=1380").replace(
        "I m((n+.5)/1024,.5/1024);",
        "I m((n+.5)/4096,.5/4096); if(n==1373)m=I(1373.9375/4096,.0625/4096);",
    )
    s = s.replace("I t(55./64,9./64);", "I t(123./128,5./128);").replace(
        "I(1.0625,.0625)", "I(1.015625,.015625)"
    )
    s = s.replace(
        "    ++cells;",
        '    ++cells; if(cells%20000==0){printf("log %ld %.7g %.7g %.7g\\n",cells,a.X.x,a.t.x,a.m.x); fflush(stdout);}',
    )
    if (
        sha256(s.encode()).hexdigest()
        != "3a790a6fcdee5342df349cf839b70b9ce3c3be4ddde30f6d8a38395de61b8017"
    ):
        raise ValueError("Review the near-end solver")
    return s


def counts(line):
    *logs, line = line.strip().splitlines()
    if any(not row.startswith("log ") for row in logs):
        raise ValueError(logs)
    v = parse(line)
    cells, depth, failed, good, exclusions, cut, germs, steps = v
    if (
        failed
        or cells != 2 * (good + exclusions + cut) - 1
        or depth > 61
        or germs + cut > cells
        or min(v) < 0
    ):
        raise ValueError(line)
    return v


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--source", action="store_true")
    indices = [*range(FIRST, 360), *range(1373, LAST)]
    p.add_argument("--tile", type=int, choices=indices)
    p.add_argument(
        "--near", action="store_true", help="Select the near-end source for --source"
    )
    args = p.parse_args()
    if not __debug__ or args.jobs < 1:
        p.error("Enable assertions and use a positive worker count")
    margins()
    code = near_source() if args.near else source()
    if args.source:
        print(code, end="")
        return
    with TemporaryDirectory() as tmp:

        def build(name, code):
            exe = Path(tmp) / name
            src = exe.with_suffix(".cpp")
            src.write_text(code)
            compile_cpp(src, exe)
            return exe

        outer, near = build("corner", source()), build("near", near_source())

        def test(j):
            exe = near if j >= 1373 else outer
            out = run([exe, str(j)], capture_output=True, check=True, text=True).stdout
            counts(out)
            print("PASS", j, out.strip().splitlines()[-1], flush=True)

        with ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(test, [args.tile] if args.tile else indices))


if __name__ == "__main__":
    main()
