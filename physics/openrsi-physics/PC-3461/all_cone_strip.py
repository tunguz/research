"""Replay the additional projected strip of ALL_CONE.md §7."""

from fractions import Fraction as Q
from inspect import getsource
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import all_cone_axis
import extended_strip as base
import verify_projected_strip as old
from verify_stable_corridor import change, FLAGS


ROOT = Path(__file__).resolve().parent


def potential():
    # Reuse the exact rational moment evaluator on the enlarged outer box.
    code = getsource(base.potential)
    for a, b in [
        (".063", ".078"),
        (".0126", ".0156"),
        (".0039", ".006"),
        (".00627", ".00778"),
        (".802", ".801"),
        (".804", ".805"),
        ('".72"', '".71"'),
        ("17.14", "17.1"),
        ('".41"', '".40"'),
        ("-.16", "-.14"),
        ("in limits:", "in limits[:1]:"),
        ("both potential boxes", "enlarged potential box"),
    ]:
        assert a in code
        code = code.replace(a, b)
    scope = dict(
        vars(base),
        LOW=Q(81, 1024) ** 2,
        HIGH=Q(361, 4096) ** 2,
        Z=Q(".00778"),
        D_MAX=Q(".08815"),
    )
    exec(code, scope)
    scope["potential"]()


def reverse():
    s = (ROOT / "all_cone_reverse.cpp").read_text()
    for a, b in [
        ("A = q(128), B = q(145, 1000)", "A = q(1040, 1000), B = q(134, 1000)"),
        ("Bound b{.25,", "Bound b{.08814,"),
        ("I d = .078125 + (.25 - .078125)", "I d = .078125 + (.08814 - .078125)"),
        ("(.5 - .5 * d) / steps", "(.5 - d / q(180)) / steps"),
        ("guess = Y + .20", "guess = Y + .07"),
        (
            "a.mmax < q(979).l && a.ymax < 8 && a.pmax < 14 && a.emax < q(185).l",
            "a.mmax < q(849).l && a.ymax < q(545).l && a.pmax < q(875).l && a.emax < q(148).l",
        ),
    ]:
        s = change(s, a, b)
    return s


def axis():
    s = all_cone_axis.DRIVER
    for a, b in [
        ("21. / 128, 11. / 128", "685. / 8192, 37. / 8192"),
        ("u + 12 * h", "u + 10 * h"),
        ("2.5 * T", "1.875 * T"),
        ("19.25 * d", "11.5 * d"),
        ("17 * d", "9.125 * d"),
        ("9.8", "8.5"),
    ]:
        s = change(s, a, b)
    s = change(s, "1.9 * T", "1.50 * T", 2)
    return (ROOT / "verify_ads_exterior.cpp").read_text().split("struct Ex {")[0] + s


def inner():
    s = old.projected()
    s = change(s, "i = 0; i < 18; i++", "i = 18; i < 19; i++")
    for a, b in [
        (".0095", ".012"),
        ("1.065", "1.080"),
        (".935", ".920"),
        ("1.05*h", "1.06*h"),
        ("b / 8.3", "b / 8.1"),
        (".16 * g", ".18 * g"),
        ("2.9 * c.rootd", "3.1 * c.rootd"),
        ("8.8 * c.rootd", "9.2 * c.rootd"),
        ("68 * c.rootd", "70 * c.rootd"),
        (".7 * g * a * f2", ".75 * g * a * f2"),
        ("1.4 * g", "1.5 * g"),
        ("1.82)", "1.81)"),
    ]:
        assert a in s
        s = s.replace(a, b)

    start = s.index("  double n = wide(y.n")
    stop = s.index("\n}", start)
    s = (
        s[:start]
        + """
      double n = wide((y.n + .5 * c.g * e.f * y.ds.mag()) / std::sqrt(b.lo));
      I p = y.dy + hull(.68, 1.00001) * y.dx;
      double lower = max(p.lo(),(-p).lo());
      return lower > 0 && y.dx.mag() < 5*lower*.9999 &&
             wide(y.y.mag()*y.ds.mag()) < lower*(17.99-10.51*sqrtd(e.m)) &&
             wide(sqrtd(e.m)*n)<13.29*lower;
    """
        + s[stop:]
    )
    return change(s, "I(j * 1., 1.)", "I(j * .9375, .9375)")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    potential()
    with TemporaryDirectory(prefix="pc3461-cone-strip-") as work:
        for name, source, args in [
            ("reverse", reverse(), []),
            ("axis", axis(), []),
            ("inner", inner(), ["2"]),
        ]:
            path = Path(work) / name
            src = path.with_suffix(".cpp")
            src.write_text(source)
            run([*FLAGS, "-I", str(ROOT), str(src), "-o", str(path)], check=True)
            run([str(path), *args], check=True)


if __name__ == "__main__":
    main()
