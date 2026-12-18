"""Proof for g >= 1/3 and S > 0. See slope_upper.md. Run with assertions enabled."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from halfline_interval import (
    audit,
    compile_cpp,
    cones,
    flow,
    parse,
    subst,
    tiles,
    verify_forcing,
)


def algebra():
    def A(m):
        return 2 * m**3 * (1 - m)

    def K(m):
        return 4 * A(m) * (1 - m) * (1 - 2 * m)

    # Necessary tests for an uncovered nonconstant stable shot.
    g0, g1 = Q(1, 3), Q(19, 50)
    assert g1**3 > Q(7, 128)
    assert 2 * g0 - K(g0) * (1 - 2 * g0) / (g0 * (1 - g0)) ** 2 > 0
    for n in range(88, 128):
        lo, hi = Q(n, 256), Q(n + 1, 256)
        cap = A(hi) * min(Q(j, 32) for i, j in tiles() if i == n)
        assert cap <= Q(7, 128)
        p = cap / g0**2
        if n <= 116:
            assert 4 * g0 * (1 - g0) * p * (p - g0) <= K(hi)
        else:
            for g in (g0, g1):
                assert 6 * g + cap / g**3 + K(lo) * g**3 / cap**2 < 4
    # Additional ranges in section 3. Work on g intervals and use
    # convexity in P only. No numerical integration is needed here.
    bounds = [
        (Q(7, 20), Q(15, 16)),
        (Q(3, 8), Q(3, 4)),
        (Q(2, 5), Q(1, 2)),
        (Q(7, 16), Q(3, 8)),
        (Q(1, 2), Q(3, 10)),
        (Q(3, 5), Q(1, 4)),
        (Q(21, 32), Q(3, 16)),
        (Q(3, 4), Q(1, 8)),
    ]
    partial = [(Q(7, 24), Q(1)), (Q(5, 16), Q(4, 5)), (Q(1, 3), Q(17, 32))]
    levels = tiles()
    for initial, cases in [(87, bounds), (96, partial)]:
        for base, r in cases:
            count = 0
            for n in range(initial, 128):
                lo = Q(n, 256) if n >= 88 else Q(1, 3)
                hi = Q(n + 1, 256)
                cap = A(hi) * min([Q(j, 32) for i, j in levels if i == n] + [Q(1)])

                def check(l, h, depth):
                    nonlocal count
                    count += 1
                    p = cap / l**2
                    if r * l >= p:
                        return
                    rad = (r * l) ** 2 + K(hi) / (h * (1 - l))
                    d = (
                        r * l
                        + Q(isqrt(rad.numerator * 2**64 // rad.denominator), 2**32)
                    ) / 2
                    if d >= p:
                        return
                    if all(6 * h + y / l + K(lo) / (l * y**2) < 4 for y in (d, p)):
                        return
                    if depth == 0:
                        raise ArithmeticError((n, l, h, r))
                    check(l, (l + h) / 2, depth - 1)
                    check((l + h) / 2, h, depth - 1)

                check(base, Q(1), 15)
            print("PASS", initial, base, r, count, "boxes")

    # Substitute m=1/3+u on the six upper tiles. Check the displayed
    # polynomial comparisons by isolating the lowest nonzero coefficient.
    import sympy as sp

    u = sp.Symbol("u")
    m = sp.Rational(1, 3) + u
    p = sp.Rational(4, 9) - 2 * u / 9
    for expr in [
        K(m) - 8 * p * (p - sp.Rational(1, 3)) / 9,
        p - 9 * A(m) * (1 - 8 * u),
        (1 + 4 * u) ** 2 * p - 2 * m * (1 - m),
    ]:
        poly = sp.Poly(expr, u)
        j = min(i for (i,), coeff in poly.terms() if coeff)
        assert (
            poly.nth(j)
            + sum(
                min(c, 0) / sp.Integer(64) ** (i - j)
                for (i,), c in poly.terms()
                if i > j
            )
            > 0
        )
    assert Q(1, 3) + Q(1, 64) > Q(11, 32)
    assert Q(3, 4096) < Q(11, 64) ** 4
    print("PASS rational bounds for the 40 existing rows and the six new tiles")


def source():
    s = flow()
    s = subst(
        s,
        "if ((2*m*(1-m)/sq(X)).lo()>2.75",
        """I press=2*m*(1-m)/sq(X);
    I K=8*m*m*m*sq(1-m)*(1-2*m);
    I curv=4*g*(1-g)*press*(press-g)-K;
    if ((3*g).hi()<1 || (g-m).lo()>0 || curv.hi()<0 || press.lo()>2.75""",
    )
    return (
        s[: s.index("  if (argc!=5)")]
        + """  assert(argc==2);
  int n=atoi(argv[1]);
  assert(n>=7 && n<=12);
  I m(1./3+1.5*ldexp(1.,-n),.5*ldexp(1.,-n)+0x1p-50);
  I t(1-8*ldexp(1.,-n),8*ldexp(1.,-n));
  Test sol;
  sol.outer=true;
  bool ok=sol.cover({I(1,8*ldexp(1.,-n)),t,m});
  sol.report();
  return !ok;
}
"""
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source", action="store_true")
    parser.add_argument("--jobs", type=int, default=3)
    opt = parser.parse_args()
    if not __debug__ or opt.jobs < 1:
        parser.error("Enable assertions and choose a positive job count")
    if opt.source:
        print(source())
        return
    algebra()
    verify_forcing()
    print("Checking the saved counts of the inherited tiles")
    audit(Path(__file__).with_name("halfline_interval.txt").read_text().splitlines())
    with TemporaryDirectory() as d:
        binary = Path(d) / "upper"
        for name, code in [("cone", cones()), ("upper", source())]:
            cpp = Path(d) / (name + ".cpp")
            cpp.write_text(code)
            compile_cpp(cpp, cpp.with_suffix(""))
        run([Path(d) / "cone"], check=True)

        def check(n):
            line = run(
                [binary, str(n)], text=True, capture_output=True, check=True
            ).stdout
            cells, depth, failed, good, exclusions, cut, germs, steps = parse(line)
            if (
                failed
                or cells != 2 * (good + exclusions + cut) - 1
                or depth > 61
                or germs + cut > cells
            ):
                raise RuntimeError(line)
            return n, line

        with ThreadPoolExecutor(opt.jobs) as pool:
            for n, line in pool.map(check, range(7, 13)):
                print(n, line.strip())
    print("PASS all six upper tiles")


if __name__ == "__main__":
    main()
