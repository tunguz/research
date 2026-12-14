"""Replay TAPERED_STRIP.md with Python, SymPy and Clang C++20."""

from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import next_strip as previous
import verify_ads_canonical as canonical
from verify_stable_corridor import FLAGS, change


def potential():
    canonical.equations()
    low, high = Q(".0115"), Q(".0215")
    assert low < Q(21, 64) ** 4 < Q(49, 128) ** 4 < high
    assert Q("1.8") ** 2 < 6 - 8 * (1 + high) / 3
    assert 6 - 8 * (1 + low) / 3 < Q("1.826") ** 2
    assert 3 * Q(".72") ** 9 / factorial(9) < Q(".000001")
    assert 12 * Q(".75") ** 24 / factorial(27) < Q(1, 2**70)

    def exp(t):
        t.within("-.72", ".72")
        p = canonical.I(1)
        for j in range(8, 0, -1):
            p = 1 + p * t / j
        return p + canonical.I("-.000001", ".000001")

    def terms(q):
        m = (1 + q) / 3
        a = 3 * m / (4 - 2 * m)
        b = a * a / 6 + Q(1, 8)
        rho = Q(1, 2) - a / 3
        v = (6 * m, 2 - 2 * m, 2 - 4 * m, -4)
        c = [x + 2 * b for x in (rho, 1 - 3 * rho, 3 * rho - 2, 0)]
        f = [y - 2 * a for y in (1, -3, 3, 0)]
        return list(zip(v, c, f))

    parts = canonical.parts
    caps = list(map(Q, ("-.279", ".031", ".355", ".696")))
    assert sum(x * w for x, w in zip(caps, [7, 5, 3, 1])) < 0
    for q in parts(low, high, 4):
        u = canonical.I("-.215", "0")
        for k, e in enumerate(parts("-.12", ".12", 48)):
            Duu = sum(v * x * x * exp(x * u + y * e) for v, x, y in terms(q))
            Duee = sum(v * x * y * y * exp(y * e) for v, x, y in terms(q))
            assert Duu.lo > Q(".56")
            assert Duee.hi < caps[max(23 - k, k - 24) // 6]
    print("PASS germ comparison", flush=True)

    for q, u, e in product(
        parts(low, high, 4), parts("-.215", ".043", 12), parts("-.088", ".088", 16)
    ):
        w = [(v * exp(x * u + y * e), x, y) for v, x, y in terms(q)]
        for i, j, lo, hi in [
            (2, 0, ".63", ".93"),
            (0, 2, "15.5", "25.7"),
            (3, 0, ".35", ".49"),
            (2, 1, ".81", "1.1"),
            (1, 2, "-1.86", ".39"),
            (0, 3, "-79", "-30"),
        ]:
            sum(v * x**i * y**j for v, x, y in w).within(lo, hi)
    for q in parts(low, high, 32):
        m = (1 + q) / 3
        (6 * m * (1 - m) / (2 - m)).within(".8", ".813")
    print("PASS post-germ moments", flush=True)


def cone():
    s = previous.cone()
    for a, b in [
        ("i < 24; i++", "i < 34; i++"),
        ("j = -64; j < 64", "j = -80; j < 80"),
        ("Data D(k, 2, M/4, E/2)", "Data D(k, 4, M/4/4, E/4)"),
        ("b.d1.mag() < .12", "b.d1.mag() < .11"),
        ("state_test(11)", "state_test(15)"),
        (
            "q(210),q(590),q(1350),q(590),q(250),q(11),q(300)",
            "q(290),q(625),q(990),q(430),q(260),q(15),q(425),q(35),q(45)",
        ),
        ("I K, C, aa, bb, g, dmax, Mmax;", "I KK, CC, aa, bb, g, dmax, Mmax, k1, c0;"),
        ("I At = aa - bb * s;", "I At = aa - bb * s, K=KK-k1*M, C=CC-c0*M;"),
        (
            "if (pmin.l <= .10 || At.l <= 0)",
            "if ((M.l<.5 && pmin.l <= .10) || At.l <= 0 || K.l<=0 || C.l<=0)",
        ),
        (" - i -\n           At", " - i + k1*M*qq -\n           At"),
        ("PT * T + .5 * (R + qq)", "PT * T + .5 * (R + qq)+c0*M*qq/C"),
    ]:
        s = change(s, a, b)
    return s


def reverse():
    s = previous.reverse()
    for a, b, n in [
        (".11", ".15", 2),
        ("q(1055, 1000)", "q(1100, 1000)", 1),
        ("q(135, 1000)", "q(136, 1000)", 1),
        ("guess = Y + .10", "guess = Y + .15", 1),
        (
            "a.mmax < q(850).l && a.ymax < q(557).l && a.pmax < 9 && a.emax < q(150).l",
            "a.mmax < q(882).l && a.ymax < q(600).l && a.pmax < q(980).l && a.emax < q(156).l",
            1,
        ),
    ]:
        s = change(s, a, b, n)
    return s


def axis():
    s = previous.axis()
    for a, b, n in [
        ("802. / 8192, 80. / 8192", "4165. / 32768, 637. / 32768", 1),
        ("1.875 * T", "2. * T", 1),
        ("11.8 * d", "12.85 * d", 1),
        ("9.5 * d", "10.5 * d", 1),
        ("1.50 * T", "1.56 * T", 2),
        ("qMax = 8.5", "qMax = 8.82", 1),
    ]:
        s = change(s, a, b, n)
    return s


def inner():
    s = previous.inner()
    # Regular-axis series. Preserve the signed cubic part of the potential.
    for a, b, n in [
        (".wt(.03125) > .5", ".wt(.03125) > .75", 2),
        ("int j = 22;", "int j = 26;", 2),
        (".07999", ".11999", 2),
        ("int n = 16)", "int n = 18)", 2),
        ("h = .015625, B = 1.5", "h = .03125, B = 1.25", 1),
        (
            "I F(I x) const { return k + delta * x / 2; }",
            """I F(I x) const { return k + delta * x / 2; }
  I J(I x) const { return I(.42,.071)*z*x*x*x/12; }
  I J1(I x) const { return I(.42,.071)*z*x*x/4; }
  I J2(I x) const { return I(.42,.071)*z*x/2; }""",
            1,
        ),
        (
            "c.P(x) + I(wide(.08 * z * D.hi * x.mag() * x.mag() * x.mag()))",
            "(c.P(x)+c.J(x))",
            1,
        ),
        ("wide(D.hi * z * z", "wide(.20 * D.hi * z * z", 1),
        ("b / 7.5", "b / 7.20", 1),
        ("wide(x.mag() + .80 *", "wide(x.mag() + .751 *", 1),
        (".04 * z * x.mag() * x.mag() * x.mag() + ", "", 1),
        (".12 * z * x.mag() * x.mag() + ", "", 1),
        (".12 * z * x.mag() * x.mag() * u.dx.mag() +", "", 1),
        (".24 * z * m + ", "", 1),
        (".80 * g * a * f2", ".85 * g * a * f2", 1),
        ("1.8 * g * m", "1.9 * g * m", 1),
        ("1.8 * g * f", "1.9 * g * f", 1),
        ("g * (2 + m + .05)", "g * (2 + 1.2*m + .05)", 1),
        ("widen(c.P(u.x), e.ey)", "widen(c.P(u.x)+c.J(u.x), e.ey)", 1),
        ("widen(c.F(u.x) -", "widen(c.F(u.x)+c.J1(u.x) -", 1),
        ("widen(c.F(u.x) * u.dx", "widen((c.F(u.x)+c.J1(u.x)) * u.dx", 1),
        (
            "widen(.5 * c.delta * u.dx",
            "widen((.5 * c.delta+c.J2(u.x + hull(-wide(.75*c.g*b.a*e.f2),0))) * u.dx",
            1,
        ),
        ("widen(c.P(xm), e.ey + var)", "widen(c.P(xm)+c.J(u.x), e.ey + var)", 1),
        ("widen(ff * dxm,", "widen(ff * dxm+c.J1(u.x)*u.dx,", 1),
    ]:
        s = change(s, a, b, n)
    # Intersections with the reverse and two-sided radial estimates.
    for a, b, n in [
        ("7.816", "8.089", 2),
        ("5.21", "5.392", 1),
        ("1.0551-.13499", "1.1002-.13599", 1),
        ("1.120", "1.23", 4),
        (".880", ".77", 4),
        ("1.085*h", "1.16*h", 1),
        (" + .018)", " + .036)", 1),
        (" - .018;", " - .036;", 1),
        ("w.x.lo() > -6.", "w.x.lo() > -5.", 1),
        ("if (r < 6.)", "if (r < 5.)", 1),
    ]:
        s = change(s, a, b, n)
    # The cone is allowed only after all state guards hold.
    for a, b in [
        ("e.m <= 3", "e.m <= 4.25"),
        ("e.f <= 1.99", "e.f <= 2.49"),
        ("<= 2.999", "<= 5.49"),
        (
            "      double n = wide((y.n",
            """      double ml=max(0.,-y.x.hi()), mh=e.m;
      if (ml>mh) throw Drop{};
      double off=.751*c.g*b.a*e.f2+2.601*c.h*mh+.000001;
      y.y=clamp(y.y,ml*sqrt(1.-.136*ml)-off,mh*sqrt(1.-.133*mh)+off);
      double n = wide((y.n""",
        ),
        (
            "1.-.168*e.m-.00001, 1.00001",
            "(1.-1.5*.136*e.m)/sqrt(1.-.136*e.m)-.00001, 1.00001-.13*ml",
        ),
        ("2.10*lower*.9999", "(2.8999-.35*e.m)*lower*.9999"),
        ("13.49-5.91", "9.89-4.31"),
        ("5.89*lower", "(6.24-.45*e.m)*lower"),
        ("i = 19; i < 21", "i = 42; i <= 48"),
        ("128., 1. / 128", "256., 1. / 256"),
        (
            "I(-5, 5), i < 16 ? I(j * .875, .875) : I(j * .9375, .9375)",
            "I(-7.5, 2.5), I(j, 1.)",
        ),
        (
            "    if (u.mu.lo() >= -.00077)\n      return true;  // UPPER_DISCRIMINANT.md or A\n",
            "",
        ),
    ]:
        s = change(s, a, b)
    return s


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    potential()
    with TemporaryDirectory(prefix="pc3461-tapered-") as work:
        for src in (cone, reverse, axis, inner):
            exe = Path(work) / src.__name__
            cpp = exe.with_suffix(".cpp")
            cpp.write_text(src())
            run(
                [*FLAGS, "-I", str(previous.ROOT), str(cpp), "-o", str(exe)], check=True
            )
            run([exe, *(["3"] if src is inner else [])], check=True)


if __name__ == "__main__":
    main()
