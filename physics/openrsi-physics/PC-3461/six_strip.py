"""Replay SIX_STRIP.md with SymPy and Clang C++20."""

from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import tapered_strip as earlier
import verify_ads_canonical as canonical
from verify_stable_corridor import FLAGS, change


def margins():
    # Transfer at r=1.8 and applicability of the affine chart.
    def upper(t):
        return sum(t**i / factorial(i) for i in range(12)) + 2 * t**12 / factorial(12)

    d = Q(52, 128) ** 2
    z = Q(".0273")
    m = (1 + d * d) / 3
    K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    assert Q(".0437721262148916249") < K < Q(".0437721262148916250")
    assert Q(".277") * upper(Q(".273") * 2 / 3) < Q(1, 3)
    assert Q(".965") * upper(Q(".33") * Q(".106")) < 1
    assert Q("1.57") ** 2 * d**3 < Q(".106") ** 2
    assert upper(Q(".33") * Q(".106") + Q(".145") * z * Q("8.82")) < Q("1.075")
    assert (36 * d**3 + Q("3.23") * d**4) / 3 < Q(".235") ** 2
    assert Q(".965") * (Q("1.8") - Q(".33") * Q(".235")) > Q("1.66")
    assert Q("1.075") * Q("6.11") * 2 < Q("13.2")
    assert upper(Q(".33") * Q(".14") + Q(".145") * Q(".273")) < Q("1.1")
    # Reverse comparison and upper/lower clamps.
    assert Q("1.055") ** 2 < Q("1.115")
    assert Q("1.115") / Q(".138") < Q("8.080")
    assert abs(2 * Q("1.115") / (3 * Q(".138")) - Q("5.3865")) < Q(".000027")
    assert Q("1.1152") - Q(".13799") * Q("8.08") > Q(".0001")
    e2 = (2 + Q("2.64") * Q("1.057")) / (Q("7.38") - Q(".041"))
    assert Q("1.057") ** 2 > Q("1.115")
    assert e2 < Q(".655")
    assert 6 * (1 + Q(".75") * z * e2) < Q("6.1")
    assert Q(".75") * z * Q("1.32") * e2 < Q(".022")
    assert Q("1.10") - Q(".022") > Q("1.057")
    assert Q(".946") ** 2 > Q(".89")
    # Energy and cubic error bounds.
    assert 3 * (6 - 8 * (1 + z) / 3) - 85 * Q(".106") / 6 - Q(".4") - Q("2.1") * z > Q(
        "7.7"
    )
    assert Q(".55") ** 2 < 4 * Q(".4") * Q(".20")
    for rad, c3, c2, C, E, B in (
        (".106", 85, "2.05", "3.73", "11.2", ".88"),
        (".03", 64, "1.26", "2.85", "8.6", ".68"),
    ):
        r = Q(rad)
        s = Q(".55") * Q(".273") + (Q(c2) / 4 + Q(".18")) * r
        t = Q(".55") * Q(".273") + (Q(c2) / 2 + Q(".36")) * r
        assert Q(c3, 24) + Q(".75") * s < Q(C)
        assert Q(c3, 8) + Q(".75") * (t + 2 * s) < Q(E)
        assert Q(c2) / 4 + Q(".36") < Q(B)
    print("PASS scalar margins", flush=True)


def potential():
    margins()
    canonical.equations()
    low, high = Q(".0214"), Q(".0273")
    assert low < Q(49, 128) ** 4 < Q(52, 128) ** 4 < high
    assert Q("1.8") ** 2 < 6 - 8 * (1 + high) / 3
    assert 6 - 8 * (1 + low) / 3 < Q("1.826") ** 2
    assert 3 * Q(".85") ** 8 / factorial(10) < Q(".000001")
    assert 12 * Q(".85") ** 26 / factorial(29) < Q(1, 2**70)

    def exp(t):
        t.within("-.85", ".85")
        p = canonical.I(1)
        for j in range(9, 0, -1):
            p = 1 + p * t / j
        return p + canonical.I("-.000001", ".000001")

    def phi(t):
        t.within("-.85", ".85")
        p = canonical.I(1)
        for j in range(9, 2, -1):
            p = 1 + p * t / j
        return p / 2 + canonical.I("-.000001", ".000001")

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
    for q in parts(low, high, 8):
        u = canonical.I("-.273", "0")
        for e in parts("-.14", ".14", 64):
            Duu = sum(v * x * x * exp(x * u + y * e) for v, x, y in terms(q))
            C = sum(v * x * y * y * phi(y * e) for v, x, y in terms(q))
            assert Duu.lo > Q(".51")
            assert C.hi < 0, (float(C.hi), float(e.lo))
    print("PASS germ comparison", flush=True)
    for q, u, e in product(
        parts(low, high, 4), parts("-.273", ".055", 12), parts("-.106", ".106", 16)
    ):
        w = [(v * exp(x * u + y * e), x, y) for v, x, y in terms(q)]
        for i, j, lo, hi in [
            (2, 0, ".60", ".96"),
            (0, 2, "14.76", "27.1"),
            (3, 0, ".332", ".500"),
            (2, 1, ".78", "1.10"),
            (1, 2, "-2.05", ".671"),
            (0, 3, "-85", "-27"),
        ]:
            sum(v * x**i * y**j for v, x, y in w).within(lo, hi)
    for q in parts(low, high, 128):
        m = (1 + q) / 3
        (6 * m * (1 - m) / (2 - m)).within(".804", ".816")
    print("PASS post-germ moments", flush=True)
    for q, u, e in product(
        parts(low, high, 4), parts("-.273", ".055", 12), parts("-.03", ".03", 16)
    ):
        w = [(v * exp(x * u + y * e), x, y) for v, x, y in terms(q)]
        for i, j, lo, hi in [(1, 2, "-1.26", "-.15"), (0, 3, "-64", "-40")]:
            sum(v * x**i * y**j for v, x, y in w).within(lo, hi)
    print("PASS local moments", flush=True)
    # h''_aff on the whole affine segment, not just the endpoints.
    K = canonical.I(".0437", ".044")
    for g in parts(".277", ".343", 32):
        H = 3 - g / (1 - g)
        y = 1 + K / (g**3 * (1 - g))

        # Enclose b=1-y^(-1/2) on the dyadic grid.
        def lower(b):
            return (1 - b) ** 2 * y.lo > 1

        def upper(b):
            return (1 - b) ** 2 * y.hi > 1

        def bisect(test, side):
            lo, hi = Q(0), Q(1)
            for _ in range(12):
                x = (lo + hi) / 2
                if test(x):
                    lo = x
                else:
                    hi = x
            return hi if side else lo

        b = canonical.I(bisect(lower, 0), bisect(upper, 1))
        F1 = 3 - b * H / 2
        F2 = H**2 * b * (2 - b) * (1 - b) / 4 + b * (3 - H) * (4 - H) / 2
        (F2 / (2 * F1**3)).within(".011", ".035")
    assert Q(".34375") + Q(".035") * Q(".273") < Q(".356")
    assert Q(".356") * Q(52, 128) * 10 < Q("1.5")
    print("PASS signed curvature", flush=True)


def cone():
    s = earlier.cone()
    for a, b in [
        ("state_test(15)", "state_test(17)"),
        (
            "q(290),q(625),q(990),q(430),q(260),q(15),q(425),q(35),q(45)",
            "q(245),q(540),q(840),q(365),q(260),q(17),q(400),q(28),q(45)",
        ),
        ("3000000", "10000000"),
        ("I(0, dmax.h)", "I(q(14).l, dmax.h)"),
    ]:
        s = change(s, a, b)
    return s


def reverse():
    s = earlier.reverse()
    for a, b in [
        ("q(1100, 1000)", "q(1115, 1000)"),
        ("q(136, 1000)", "q(138, 1000)"),
        ("b{.15", "b{.17"),
        ("(.15 - .078125)", "(.17 - .078125)"),
        ("q(600).l", "q(611).l"),
        ("q(980).l", "q(1000).l"),
        ("q(156).l", "q(157).l"),
    ]:
        s = change(s, a, b)
    a = s.index("struct Bound {")
    b = s.index("    if (R.l >= 0")
    c = s.index("  bool run(array", b)
    lower = s[a:b].replace("struct Bound {", "struct Lower {")
    lower += "    I t = t1 - X * R * fp0 / f;\n    return t.h < 0;\n  }\n"
    lower += s[c : s.index("void verify_polynomial()", c)]
    s = s[:a] + lower + s[a:]
    s = change(
        s,
        "  verify_polynomial();",
        """  verify_polynomial();
  Lower low{.17,q(89),I(2)/15,q(132)};
  if (!low.run({I(.14,low.dmax.h),I(0,q(610).h),I(-1,low.R0.h),I(-1,1)})) return 1;
  printf("PASS lower sign %ld cells\\n", low.calls);""",
    )
    return s


def axis():
    s = earlier.axis()
    for a, b, n in [
        ("4165. / 32768, 637. / 32768", "5105. / 32768, 303. / 32768", 1),
        ("1.56 * T", "1.57 * T", 2),
        ("10.5 * d", "10.8 * d", 1),
        ("12.85 * d", "13.2 * d", 1),
    ]:
        s = change(s, a, b, n)
    return s


def inner():
    s = earlier.inner()
    for a, b, n in [
        (".11999", ".13999", 2),
        (".wt(.03125) > .75", ".wt(.03125) > .85", 2),
        ("int j = 26;", "int j = 28;", 2),
        ("I(.42,.071)", "I(.416,.085)", 3),
        ("b / 7.20", "b / 6.78", 1),
        ("3.6 * c.rootd", "3.73 * c.rootd", 1),
        (".85 * g * a * f2", ".88 * g * a * f2", 1),
        ("10.8 * c.rootd", "11.2 * c.rootd", 1),
        ("1.9 * g *", "2.05 * g *", 2),
        ("79 * c.rootd", "85 * c.rootd", 1),
        ("8.089", "8.080", 2),
        ("5.392", "5.3865", 1),
        ("1.1002-.13599", "1.1152-.13799", 1),
        ("1.23", "1.28", 4),
        (".77", ".72", 4),
        ("1.16*h", "1.19*h", 1),
        (".036", ".049", 2),
        ("w.x.lo() > -5.", "w.x.lo() > -4.6", 1),
        ("if (r < 5.)", "if (r < 4.6)", 1),
        ("e.m <= 4.25", "e.m <= 4.", 1),
        ("2.8999-.35", "2.4499-.28", 1),
        ("9.89-4.31", "8.39-3.66", 1),
        ("6.24-.45", "5.39-.45", 1),
        ("i = 42; i <= 48", "i = 49; i <= 51", 1),
        ("I(-7.5, 2.5)", "I(-8, 2)", 1),
    ]:
        s = change(s, a, b, n)
    for a, b, n in [
        (".72", ".89", 4),
        ("1.28", "1.116", 4),
        ("if (r < 4.6)", "if (r < 6.0)", 1),
        ("w.x.lo() > -4.6", "w.x.lo() > -6.0", 1),
        (".049", ".022", 2),
        ("1.19*h", "1.10*h", 1),
        (
            "I dv = u.nu + I(0,wide(.1*u.rootd.mag()*this->z.hi()*u.mu.mag()*u.mu.mag()));",
            "I dv=u.nu-I(.023,.013)*u.rootd*this->z*u.mu*u.mu;",
            1,
        ),
        (
            "I widen(I a",
            """
I prod(I a,I b){
 double l=a.lo(),u=a.hi(),m=b.lo(),n=b.hi();
 double f=std::min({l*m,l*n,u*m,u*n}),g=std::max({l*m,l*n,u*m,u*n});
 return hull(f-roundbound(abs(f)),g+roundbound(abs(g)));
}
I widen(I a""",
            1,
        ),
        ("I p = y.dy + hull(", "I p = y.dy + prod(hull(", 1),
        ("ml) * y.dx;", "ml),y.dx);", 1),
        ("(c.F(u.x)+c.J1(u.x)) * u.dx", "prod(c.F(u.x)+c.J1(u.x),u.dx)", 1),
        ("ff * dxm+c.J1(u.x)*u.dx", "prod(ff,dxm)+prod(c.J1(u.x),u.dx)", 1),
        ("2 * u.s * u.ds", "2 * prod(u.s,u.ds)", 1),
        ("2 * rl * y", "2 * prod(rl,y)", 1),
        ("return (k + delta * x / 4) * x;", "return prod(k + delta * x / 4,x);", 1),
        ("1.00001-.13*ml", "(1.-1.5*.134*ml)/sqrt(1.-.134*ml)+.00001", 1),
        ("B = 1.25", "B = 1.5", 1),
        ("int n = 18)", "int n = 20)", 2),
        ("i < 8; i++) {\n      I v", "i < 64; i++) {\n      I v", 1),
        ("/ 16., 1. / 16.", "/ 128., 1. / 128.", 1),
        ("b / 6.78", "b / 7.70", 1),
        (".15 * d3", ".14 * d3", 2),
        (".3 * d3", ".275 * d3", 1),
        ("    ex = wide(", "    bool rt=wide(d3*sa*f)<.03;\n    ex = wide(", 1),
        ("3.73 * c.rootd", "(rt?2.85:3.73) * c.rootd", 1),
        ("11.2 * c.rootd", "(rt?8.6:11.2) * c.rootd", 1),
        ("85 * c.rootd", "(rt?64.:85.) * c.rootd", 1),
        ("2.05 * g *", "(rt?1.26:2.05) * g *", 2),
        (".88 * g * a * f2", "(rt?.68:.88) * g * a * f2", 1),
        (
            "    total++;",
            "    total++;\n    I vmax=I(.356)*u.rootd*(-u.mu);\n    if(u.nu.lo()>vmax.hi()||(-u.nu).lo()>vmax.hi()) {drops++;return true;}",
            1,
        ),
        ("I(-8, 2), I(j, 1.)", "I(-8, 2), I(.75*j,.75)", 1),
    ]:
        s = change(s, a, b, n)
    s = change(s, "du = wide(u.dx.mag() + 1.8 *", "du = wide(u.dx.mag() + 1.50 *")
    s = change(s, "i = 49; i <= 51; i++", "i = 51; i >= 49; i--")
    s = change(
        s,
        "      steps += test.steps;",
        r"""      printf("bin %zu steps %ld cone %ld exclusions %ld depth %d\n",i,test.steps,test.passes,test.drops,test.md);
      fflush(stdout);
      steps += test.steps;""",
    )
    return s


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    potential()
    with TemporaryDirectory(prefix="pc3461-six-") as work:
        for src in (cone, reverse, axis, inner):
            exe = Path(work) / src.__name__
            cpp = exe.with_suffix(".cpp")
            cpp.write_text(src())
            run(
                [*FLAGS, "-I", str(earlier.previous.ROOT), str(cpp), "-o", str(exe)],
                check=True,
            )
            run([exe, *(["3"] if src is inner else [])], check=True)


if __name__ == "__main__":
    main()
