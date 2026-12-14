"""Replay all three certificates of UNIFORM_MODE.md, including the cones alone."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import verify_quadratic_mode

ROOT = Path(__file__).resolve().parent


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    a0 = Q(".0272")
    assert a0 < 3 * Q(44880, 131072) - 1 < Q(169, 1024) ** 2
    assert 30 * Q("5e-7") < (Q(".98") * a0**2 - Q(".99") * Q(".024") ** 2) / 6
    assert Q(".012") ** 2 * 2**16 > Q("2.75")
    assert Q(".012") ** 2 * Q(".0041") > Q("5e-7")
    assert Q(4, 81) / (1 + Q("4.5") * a0) + Q("5e-6") < Q(4, 81)
    for j in range(64):
        y = Q(1, 3) + Q(j, 384)
        assert 8 * (y + Q(1, 384))**2 * (1 - y) * (3 - 4 * y) < Q("1.3")
    # Affine segment, small g.
    assert Q("1.9") + 6 * (Q(1, 128) + Q("1e-5")) < Q("1.95")
    # Larger g. Force (6-4g)P - 2g^2 < 1.97 by the jet equation.
    for i in range(200, 334):
        lo, h = Q(i, 1000), Q(i + 1, 1000)
        p = (Q("1.97") + 2 * lo**2) / (6 - 4 * lo)
        assert p > h
        assert 2 * lo * p * (2 * (1 - h) * (p - h) - Q("5e-6")) > Q(32, 729)
    length = Q("2.5e-7")
    assert 18 * length / (1 - length) < Q("5e-6")
    assert Q("1.98") * length / (1 - length) < Q("5e-7")
    # Conservative upper bounds use wider panels than the binary endpoints.
    for h, r in zip([1, "1.5", "2.25", "3.5", 6], [".02499", ".049", ".124", ".269", ".399"]):
        assert Q("5.001e-7") * Q(h) / Q(r) ** 3 < Q(".033")
        assert Q("5.001e-7") * Q(h) / Q(r) < Q(".000021")
    delta = 6 * (Q(".5") * Q(".033") + Q(".3") * Q(".00081")) / Q(".98")
    assert Q(".93") ** 2 < 1 - delta and 1 + delta < Q("1.07") ** 2
    assert Q(2, 3) * (1 / Q(".93") - 1) < Q(".051")
    assert Q(".033") / Q(".93") ** 2 + Q("2.25") * Q(".051") ** 2 < Q(".045")
    # Axis sensitivity and the short initial step.
    assert Q("2.2") / Q("1.4") < Q("1.6") and 3 / (7 * Q("1.4")) < Q(".31")
    loss = Q("5e-7") * (Q("1.6") + Q(".31") / a0) / a0
    for b, end in [(".32", ".25"), (".40", ".5")]:
        assert Q("1.6") * Q(end) + Q(".31") < 18 * (
            Q(b) * Q(".329") - loss
        ) / Q("2.1")
    eps = Q(1, 65536) / a0
    assert Q("1.001") * eps / 10 < Q(".008") ** 2
    assert 1 + eps * Q("4.4") < Q("1.01")
    assert 18 + eps * (110 + 44) < 19
    assert Q("1.01") ** 2 + (Q(".008") * Q("4.4")) ** 2 < Q("1.099")
    assert 19**2 + (Q(".008") * (110 + 6 * Q("4.4"))) ** 2 < 20**2
    # Continuation and angular bounds, for each incoming cone.
    for row in [
        (".40", ".52", ".65", "7/8", "2.90", ".18", ".31", "1.15"),
        (".50", ".16", ".33", "1/2", "2.66", ".24", ".55", ".88"),
        (".58", ".10", ".15", "25/64", "2.43", ".29", ".70", ".85"),
    ]:
        d, M, p, E, om, v, b1, g = map(Q, row)
        assert Q(".28") > b1 * E and g * om > 1
        assert -2 * M + Q("2.2") * om * E**2 > Q("2.2") * (p + Q("1.1") * M)
        assert (2 + Q("2.2") * (1 + d**2 * g)) / (Q("2.2") * (1 - v)) < Q("1.875") ** 2
    print("PASS uniform-mode margins", flush=True)


def checked(s, digest, edits):
    if sha256(s.encode()).hexdigest() != digest:
        raise RuntimeError("Review the parent proof before replay")
    for old, new in edits:
        if old not in s:
            raise RuntimeError(old)
        s = s.replace(old, new)
    return s


def cones():
    s = checked(
        verify_quadratic_mode.cone(),
        "1977e6c348d143ee1213e8946238b9ec34053bda4c343dc9ae32364f98ec11cf",
        [
            ("void state_test(int dv)", "void state_test(int dv, int om, int ref, int idx, int e, double b1)"),
            ("q(198)", "q(om)"), ("q(38)", "q(ref)"),
            ("i / 160., (i + 1) / 160.", "i / double(idx), (i + 1) / double(idx)"),
            ("j = -20; j < 20;", "j = -e; j < e;"),
            ("b.d1.mag() < .89", "b.d1.mag() < b1"),
            ("D.F.h < 1.1", "D.F.h < 1.2"),
            ("q(105).h", "q(110).h"),
        ],
    )
    return s[:s.index("int main(")] + """
int main() {
  state_test(40, 290, 18, 28, 56, .31);
  state_test(50, 266, 24, 80, 32, .55);
  state_test(58, 243, 29, 128, 25, .70);
  Audit a{q(100), q(125), q(270), q(150), q(115), q(40), q(52), q(40), q(0)};
  Audit b{q(85), q(73), q(149), q(69), q(88), q(50), q(16), q(25), q(28)};
  Audit c{q(82), q(64), q(141), q(60), q(85), q(58), q(10), q(18), q(39)};
  return a.run() && b.run() && c.run() ? 0 : 1;
}
"""


def axis():
    # Postpone the positive-xi guard until after the new axis-only exclusions.
    s = checked(
        (ROOT / "quadratic_mode.cpp").read_text(),
        "42a728970344e28bb37c595a109afd5edd06d7f89dae157efded7edc9bc1d28b",
        [("    if (mu.l > 0)\n      assert((mu * 4 / 3 - I(kk) * r).l >= 0);", "")],
    )
    return s[:s.index("bool cover(double limit")] + (ROOT / "uniform_axis.cpp").read_text()


def cut():
    s = checked(
        (ROOT / "quadratic_cut.cpp").read_text(),
        "95aba1c6753cd9b0f7f972ae4e5bd6a539274d7c90a6397da9bdf9c0fbdefbd6",
        [
            ("E = 2, T = 200", "E = 1.1, T = 20"),
            ("Flow(I mm, double b0", "Flow(I mm, I b0"),
            ("sym(b0)", "b0"),
            ("advance(B, w, 1.2)", "advance(B, w, 1.1)"),
            ("advance(C, w, 160)", "advance(C, w, 22)"),
            ("1.2 * sqrt(E", "1.04 * sqrt(E"),
            ("n < 6;", "n < 24;"),
            ("Y *= 1.25", "Y *= 1.1"), ("U *= 1.5", "U *= 1.2"),
            ("w > .9 && impossible()", "w > .6 && impossible()"),
            ("N - .32 * a", "N - (a.v.hi < .25 ? .32 : .40) * a"),
            ("F.v.hi > 2.5", "F.v.hi > 2.1"),
            ("I(100) * k.v", "I(18) * k.v"),
            ("M0.v.hi < .05999", "M0.v.hi < Mmax"),
            ("pc.v.hi < .081", "pc.v.hi < pmax"),
            ("I(73) / 100 * a.v", "edge * a.v"),
            ("I(8) / 10 * D1", "K * D1"),
            (".2915 * D1 * D1", "I(Cmax) * Cmax * D1 * D1"),
            ("I(121) / 100 - I(45) / 100 * (rt(M0.v) + 1 + Rc.v)",
             "I(aa) - .0001 - bb * rt(M0.v) - ar * (1 + Rc.v)"),
            ("0x1p-20;", "0x1p-15;"), ("0x1p-27)", "0x1p-24)"),
        ],
    )
    i = s.index("  Rc.v.lo = max")
    s = s[:i] + """
  if (M0.v.lo <= 0)
    return false;
  using Row = array<double, 8>;
  double q = a.v.hi;
  auto [Mmax, pmax, K, Cmax, aa, bb, ar, edge] =
      q < .0289 ? Row{1.99, 1.99, 2.04, 4.39, 6.39, 3.86, 0, 1.91}
    : q < .0361 ? Row{1.99, 1.99, 1.74, 3.39, 5.19, 3.06, 0, 1.91}
    : q < .0625 ? Row{1.48, 1.99, 1.34, 1.99, 3.89, 2.26, 0, 1.91}
    : q < .09   ? Row{1.19, 1.99, 1.18, 1.70, 3.09, 1.82, 0, 1.70}
    : q < .16   ? Row{.5199, .6499, .999, 1.249, 2.699, 1.501, 0, 1.151}
    : q < .25   ? Row{.1599, .3299, .849, .729, 1.489, .69, .281, .881}
    : q < .335  ? Row{.0999, .1499, .819, .639, 1.409, .601, .391, .851}
                 : Row{.05999, .08099, .799, .539, 1.21, .45, .45001, .73001};
""" + s[i:]
    return s[:s.index("int main(")] + (ROOT / "uniform_cut.cpp").read_text()


def main():
    checks = {"cones": cones, "axis": axis, "cut": cut}
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--part", choices=checks)
    args = parser.parse_args()
    margins()
    flags = [
        "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
        "-ffp-contract=off", "-fno-fast-math", "-frounding-math",
    ]
    with TemporaryDirectory() as temp:
        for name, generate in checks.items():
            if args.part and name != args.part:
                continue
            src = Path(temp) / (name + ".cpp")
            exe = src.with_suffix("")
            src.write_text(generate())
            run(["clang++", *flags, "-I", ROOT, src, "-o", exe], check=True)
            run([exe], check=True)


if __name__ == "__main__":
    main()
