"""Replay NEXT_STRIP.md using Python, SymPy and Clang C++20."""

from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import all_cone_strip as base
from verify_stable_corridor import FLAGS, change
import verify_ads_canonical as canonical

ROOT = Path(__file__).resolve().parent


def potential():
    Interval, parts = canonical.I, canonical.parts
    canonical.equations()
    assert Q(".0077") < Q(361, 4096) ** 2 < Q(441, 4096) ** 2 < Q(".0116")
    assert Q("1.81") ** 2 < 6 - 8 * (1 + Q(".0116")) / 3
    assert 6 - 8 * (1 + Q(".0077")) / 3 < Q("1.826") ** 2
    assert 2 * Q(".42") ** 7 / factorial(7) < Q(".000001")
    assert 12 * Q(".5") ** 20 / factorial(23) < Q(1, 2**70)

    def exp(t):
        t.within("-.42", ".42")
        p = Interval(1)
        for j in range(6, 0, -1):
            p = 1 + p * t / j
        return p + Interval("-.000001", ".000001")

    for q, u, e in product(
        parts(".0077", ".0116", 6),
        parts("-.117", ".024", 8),
        parts("-.055", ".055", 12),
    ):
        m = (1 + q) / 3
        a = 3 * m / (4 - 2 * m)
        b = a * a / 6 + Q(1, 8)
        rho = Q(1, 2) - a / 3
        v = (6 * m, 2 - 2 * m, 2 - 4 * m, -4)
        c = [x + 2 * b for x in (rho, 1 - 3 * rho, 3 * rho - 2, 0)]
        f = [y - 2 * a for y in (1, -3, 3, 0)]
        w = [v[j] * exp(c[j] * u + f[j] * e) for j in range(4)]
        for i, j, lo, hi in [
            (2, 0, ".69", ".88"),
            (0, 2, "17", "23.4"),
            (3, 0, ".39", ".48"),
            (2, 1, ".85", "1.1"),
            (1, 2, "-1.42", "-.1"),
            (0, 3, "-68", "-38"),
        ]:
            moment = sum(val * ci**i * fi**j for val, ci, fi in zip(w, c, f))
            moment.within(lo, hi)
        (6 * m * (1 - m) / (2 - m)).within(".801", ".808")
    for q, u, e in product(
        parts(".0077", ".0116", 6), parts("-.117", "0", 8), parts("-.08", ".08", 12)
    ):
        m = (1 + q) / 3
        a = 3 * m / (4 - 2 * m)
        b = a * a / 6 + Q(1, 8)
        rho = Q(1, 2) - a / 3
        v = (6 * m, 2 - 2 * m, 2 - 4 * m, -4)
        c = [x + 2 * b for x in (rho, 1 - 3 * rho, 3 * rho - 2, 0)]
        f = [y - 2 * a for y in (1, -3, 3, 0)]
        Duu = sum(w * x * x * exp(x * u + y * e) for x, y, w in zip(c, f, v))
        assert Duu.lo > Q(".65")
        Duee = sum(w * x * y * y * exp(y * e) for x, y, w in zip(c, f, v))
        assert Duee.hi < Q(".20")
        if e.lo >= Q("-.04") and e.hi <= Q(".04"):
            assert Duee.hi < Q("-.22")
    print("PASS germ comparison", flush=True)
    print("PASS post-germ moments", flush=True)


def cone():
    s = (ROOT / "all_cone.cpp").read_text()
    s = change(s, "i < 16; i++", "i < 24; i++")
    s = change(s, "j = -48; j < 48", "j = -64; j < 64")
    s = change(s, "Data D(k, 1, M, E)", "Data D(k, 2, M/4, E/2)")
    s = change(s, "b.d1.mag() < .16", "b.d1.mag() < .12")
    s = (
        s[: s.index("  state_test(30);")]
        + """
  state_test(11);
  Audit test{q(210),q(590),q(1350),q(590),q(250),q(11),q(300)};
  if(!test.run()) return 1;
}
"""
    )
    return s


def reverse():
    s = base.reverse()
    for a, b, n in [
        (".08814", ".11", 2),
        ("q(1040, 1000)", "q(1055, 1000)", 1),
        ("q(134, 1000)", "q(135, 1000)", 1),
        ("guess = Y + .07", "guess = Y + .10", 1),
        (
            "a.mmax < q(849).l && a.ymax < q(545).l && a.pmax < q(875).l && a.emax < q(148).l",
            "a.mmax < q(850).l && a.ymax < q(557).l && a.pmax < 9 && a.emax < q(150).l",
            1,
        ),
    ]:
        s = change(s, a, b, n)
    return s


def axis():
    s = base.axis()
    for a, b in [
        ("685. / 8192, 37. / 8192", "802. / 8192, 80. / 8192"),
        ("11.5 * d", "11.8 * d"),
        ("9.125 * d", "9.5 * d"),
    ]:
        s = change(s, a, b)
    return s


def inner():
    s = base.inner()
    # Two Taylor remainders and the cap bound checked over the entire germ.
    for a, b, n in [
        (".wt(.03125) > .25", ".wt(.03125) > .5", 2),
        ("int j = 16; j >=", "int j = 22; j >=", 2),
        (".05499", ".07999", 2),
        ("int n = 18)", "int n = 16)", 1),
        ("i = 18; i < 19", "i = 19; i < 21", 1),
        ("1.080", "1.120", 4),
        (".920", ".880", 4),
        ("1.06*h", "1.085*h", 1),
        (".012)", ".018)", 1),
        (".012;", ".018;", 1),
        ("b / 8.1", "b / 7.5", 1),
        ("1.81)", "1.80)", 4),
        ("3.1 * c.rootd", "3.6 * c.rootd", 1),
        ("9.2 * c.rootd", "10.8 * c.rootd", 1),
        ("70 * c.rootd", "79 * c.rootd", 1),
        (".18 * g", ".22 * g", 1),
        (".75 * g * a * f2", ".80 * g * a * f2", 2),
        ("1.5 * g", "1.8 * g", 4),
        ("1.1 * g", "1.2 * g", 1),
        (".55 * d3", ".6 * d3", 3),
        (".14 * d3", ".15 * d3", 2),
        (".275 * d3", ".3 * d3", 1),
    ]:
        s = change(s, a, b, n)
    # Use the reverse barrier as soon as R <= 2 is guaranteed.
    pos = s.index("  if (c.k.x == 1. && c.k.r == 0. && b.lo")
    s = (
        s[:pos]
        + """
  if (b.lo >= .56) {
    double l=max(0.,-y.x.hi()), r=min(7.816,-y.x.lo());
    if (l>r) throw Drop{};
    double t=max(l,min(r,5.21));
    y.y=clamp(y.y,y.y.lo(),wide(t*sqrt(1.0551-.13499*t)));
    y.x=clamp(y.x,-7.816,0.);
  }
"""
        + s[pos:]
    )
    for a, b in [
        ("e.m <= 2", "e.m <= 3"),
        ("e.f <= 1.49", "e.f <= 1.99"),
        ("<= 1.999", "<= 2.999"),
        ("hull(.68, 1.00001)", "hull(1.-.168*e.m-.00001, 1.00001)"),
        ("5*lower*.9999", "2.10*lower*.9999"),
        ("17.99-10.51", "13.49-5.91"),
        ("13.29*lower", "5.89*lower"),
    ]:
        s = change(s, a, b)
    return s


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    potential()
    with TemporaryDirectory(prefix="pc3461-next-strip-") as work:
        for src in (cone, reverse, axis, inner):
            exe = Path(work) / src.__name__
            cpp = exe.with_suffix(".cpp")
            cpp.write_text(src())
            run([*FLAGS, "-I", str(ROOT), str(cpp), "-o", str(exe)], check=True)
            run([exe, *(["4"] if src is inner else [])], check=True)


if __name__ == "__main__":
    main()
