"""Check the constrained tangent tests of ENDPOINT_CONE.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import verify_energy_cone
from verify_energy_cone import replace

ROOT = Path(__file__).resolve().parent
# Hundredths except r (thousandths).
# M, r, Hmax, Imax, K, C, A0, b_r, g, low, alpha
ROWS = {
    "A": (19, 24, 20, 0, 94, 86, 140, 79, 77, 15, 46),
    "B": (21, 140, 28, 25, 95, 90, 145, 87, 77, 16, 46),
}


def margins(row):
    verify_energy_cone.margins("71")
    M, r, H, angular_cap, _, _, _, _, g, _, _ = (Q(i, 100) for i in ROWS[row])
    r /= 10
    assert M <= Q(".27") and (1 + Q("2.1") * r) * M <= H
    assert 0 <= r <= Q(".9") and Q(1) / (1 - M / 6) < Q("1.05")
    assert Q(7, 4) * Q("1.98") / 4 > 2 * H and g * Q("1.98") > 1
    if angular_cap:
        rho = Q("1.05") * r
        assert Q(1.10) < Q("1.101")
        assert (Q("1.101") * M) ** 4 * (1 + rho) < angular_cap**4 * (1 - rho)


DECAY = """
    stage=7;
    if (R.h>0) {
      I eta=q(68), zeta=q(32);
      I v=1-eta*z*sq(x)+zeta*z*d*x*y;
      I minus=qq+2*eta*d*x*y+zeta*z*(d*R*x*y+x*(sq(O)*x+z*s*Vx/6)-sq(y));
      if (v.l<=0 || v.h>=1.10 || (minus-.5*v).l<=0) return false;
      I rho=R*(1+u*M);
      if ((sq(sq(M*v))*(1+rho)-sq(sq(icut))*(1-rho)).l>0) return true;
    }
"""


K_FACE = """
    I ak=-F-R*L, at=1-.75*z*R*sq(x)/j;
    I ax=(1.5*z*x*(F-.5*sq(R))-3*sq(O)*x-.5*z*s*Vx)/H, ay=-3*yt;
    stage = 4;
    for (int i : {-1,1}) {
      I c0=K*(2*L+i*PK*K)-i, a0=K*PT+i*.75*z*sq(x)/j, b0=K*Px+i*1.5*z*R*x/H;
      if ((c0-At*a0.mag()-C*b0.mag()).l > 0) continue;
      bool good=false;
      for (double mu : {-.125,-.25,-.0625,-.375,.125,.25,.5}) {
        I lambda=mu*i;
        if ((c0+lambda*(R+i*K*ak)-At*(a0+lambda*at).mag()
             -C*hyp(b0+lambda*ax,lambda*ay)).l > 0) {
          good=true;
          break;
        }
      }
      if (!good) return false;
    }
"""

ANGLE = """
    stage = 6;
    for (double mu : {0., .125, .0625, .25, .5}) {
      I p=mu*ax, qy=mu*ay;
      bool good=true;
      for (int i : {-1,1}) for (int h : {-1,1}) {
        if (!good) break;
        I T=i*At, K0=h*K, b0=R+ak*K0+at*T;
        if (!quadratic(L+PK*K0+PT*T+.5*(R+qq),
                       C*Px+.5*H*x*T/(j*C)+b0*p,
                       (.5*(yt+d*R*x)*T/j-kap*K0)/C+b0*qy,
                       -D11+p*C*ax,-D12+C*(p*ay+qy*ax),qy*C*ay,16))
          good=false;
      }
      if (good) return true;
    }
    return false;
  }
"""


def source(row):
    s = verify_energy_cone.source("71")
    if sha256(s.encode()).hexdigest() != (
        "580acbfd80efdd21fab902b84b0a7283436b0ea698a377e5943d8a9174c49974"
    ):
        raise ValueError("Review the upstream energy cone")
    m, _, cap, icut, K, C, aa, bb, g, low, alpha = ROWS[row]
    s = s[: s.index("  Audit row{")]
    s = replace(s, "I(q(62).l, dmax.h)", "I(q(67).l, dmax.h)")
    s = replace(
        s,
        "I K, C, aa, bb, g, dmax, Mmax, low, alpha;",
        "I K, C, aa, bb, g, dmax, Mmax, low, alpha, Hmax;",
    )
    s = replace(s, "7*M*sq(t)-8*Mmax", "7*M*sq(t)-8*Hmax")
    s = replace(s, "M*(1-q(9)*M+R*qq)-Mmax", "M*(1-q(9)*M+R*qq)-Hmax")
    if icut:
        marker = "    I V = sq(H);"
        s = replace(s, marker, DECAY.replace("icut", f"q({icut})") + marker)
    s = (
        s[: s.index("    stage = 4;", s.index("struct Audit {"))]
        + K_FACE
        + s[s.index("    // The radial boundary sign") :]
    )
    a = s.index("    stage = 6;", s.index("struct Audit {"))
    s = s[:a] + ANGLE + s[s.index("  bool cover(array<I, 5>", a) :]
    args = ", ".join(f"q({i})" for i in (K, C, aa, bb, g, 71, m, low, alpha, cap))
    return (
        s
        + f"""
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
        src = Path(tmp) / "endpoint_cone.cpp"
        exe = src.with_suffix("")
        for row in [args.row] if args.row else ROWS:
            margins(row)
            src.write_text(source(row))
            run(["clang++", *flags, src, "-o", exe], check=True)
            run([exe], check=True)


if __name__ == "__main__":
    main()
