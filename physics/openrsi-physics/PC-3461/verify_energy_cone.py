"""Verify the incoming tests of ENERGY_CONE.md with interval arithmetic."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import verify_higher_cone

ROOT = Path(__file__).resolve().parent
# All in hundredths. Row: d_max, M, K, C, A0, b_r, g, low, alpha.
ROWS = {
    "66": (66, 27, 100, 98, 161, 98, 83, 14, 47),
    "68": (68, 20, 93, 89, 150, 85, 80, 13, 46),
    "68b": (68, 22, 97, 93, 153, 91, 78, 14, 46),
    "71": (71, 14, 90, 78, 139, 78, 75, 12, 46),
}


def margins(row):
    d, m, _, _, _, _, g, _, _ = ROWS[row]
    assert 62 <= d <= 71
    omega_floor = 6 - 8 * (1 + Q(71, 100) ** 2) / 3
    assert omega_floor > Q("1.98") and omega_floor * g > 100
    assert m <= 27 and Q(7, 4) * omega_floor / 4 > 2 * Q(m, 100)
    assert Q(1, 1) / (1 - Q(m, 600)) < Q("1.05")
    assert Q(3**22, factorial(25)) / (1 - Q(3, 26)) < Q(1, 2**40)
    assert Q("-.41") < Q(-0.4) and Q("0.0025") <= Q(0.0025)


def replace(s, old, new):
    if s.count(old) != 1:
        raise ValueError(f"Unexpected source near {old!r}")
    return s.replace(old, new)


def common():
    s = (ROOT / "mid_cone.cpp").read_text()
    if sha256(s.encode()).hexdigest() != (
        "ee4dfe86644cd6c3e0488fdd5c0ba5a77387760e785d81d51615e7d7f0bfc2fe"
    ):
        raise ValueError("Review the upstream interval arithmetic")
    s = replace(s, "remainders on [-1,1]", "remainders on [-3,3]")
    s = replace(s, "x.mag()<=1", "x.mag()<=3")
    s = replace(s, "x^12/15!, |tail| <= 2/16!", "x^21/24!, |tail| <= 2*3^22/25!")
    s = replace(s, "j=15;j>=4", "j=24;j>=4")
    # At a minimum on the circle, the first angular derivative vanishes.
    return replace(
        s,
        """for(int j=0;j<4;j++) for(int i=-bins;i<bins;i++) {
        Circle z(I(double(i)/bins,double(i+1)/bins),j);""",
        """assert(bins == 16);
    I defect=(hyp(a,b)+2*I(hyp(u-w,v)))/(2*bins*bins);
    c=c-defect;
    for(int j=0;j<4;j+=2) for(int i=-bins;i<=bins;i++) {
        Circle z(I(double(i)/bins),j);""",
    )


def source(row):
    s = verify_higher_cone.source(68)
    if sha256(s.encode()).hexdigest() != (
        "8ab47e1f98fe5e03855840eeac9f3f69fa3bb418e5ea2769004ce2ba43d19d9f"
    ):
        raise ValueError("Review the upstream cone")
    s = s[: s.index("  state_test(68,")]
    s = replace(s, '#include "mid_cone.cpp"', common())
    first, last = s.index("void state_test("), s.index("struct Audit {")
    s = (
        s[:first]
        + """
void zero_slice() {
  for (int l=620; l<710; ++l) {
    Param k(I(q(l,1000).l, q(l+1,1000).h));
    Baseline base(k, I(0));
    for (int j=-32; j<32; ++j) {
      I E(j/64., (j+1)/64.);
      assert((base.d2(k,E)-1.75*sq(k.O)).l > 0);
    }
  }
  puts("PASS zero-deficit slice");
}
"""
        + s[last:]
    )
    s = replace(s, "I(-1, q(110).h)", "I(-1, 1)")
    s = replace(s, "I(q(64).l, dmax.h)", "I(q(62).l, dmax.h)")
    s = replace(
        s,
        "Baseline base(k, M);",
        """if ((sq(R)*sq(1+u*M)).l > 1.) return true;
    Baseline base(k, M);""",
    )
    s = replace(
        s,
        "if (qq.l <= .005",
        """if ((7*M*sq(t)-8*Mmax).l>0 ||
        (R.l>0 && (M*(1-q(9)*M+R*qq)-Mmax).l>0)) return true;
    if (qq.l > 2.) return true;
    if (qq.l <= .005""",
    )
    s = replace(s, "pmin.l <= .005", "pmin.l <= -.4")
    d, m, K, C, aa, bb, g, low, alpha = ROWS[row]
    args = ", ".join(f"q({i})" for i in (K, C, aa, bb, g, d, m, low, alpha))
    return (
        s
        + f"""
  zero_slice();
  Audit row{{{args}}};
  return row.run() ? 0 : 1;
}}
"""
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--row", choices=ROWS)
    args = parser.parse_args()
    flags = [
        "-std=c++20",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-ffp-contract=off",
        "-fno-fast-math",
        "-frounding-math",
    ]
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "energy_cone.cpp"
        exe = src.with_suffix("")
        for row in [args.row] if args.row else ROWS:
            margins(row)
            src.write_text(source(row))
            run(["clang++", *flags, src, "-o", exe], check=True)
            run([exe], check=True)


if __name__ == "__main__":
    main()
