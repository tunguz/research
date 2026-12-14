"""State, barrier and tangent checks for HALF_CONE.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import verify_uniform_mode

ROOT = Path(__file__).resolve().parent
# Values in hundredths. Index is maximum d. Entries are Omega^2 floor,
# ceiling on .75d/Omega, and floor on the ratio b2/Omega^2.
ROWS = {48: (271, 22, 220), 50: (266, 24, 222)}


def margins(d):
    om, v, b = (Q(i, 100) for i in ROWS[d])
    M, p, E, R = map(Q, (".36", ".78", ".75", "1.10"))
    assert Q(16, 44) > M and R**2 > Q("1.20")
    assert Q(".28") > Q(".37") * E
    assert -2*M + b*om*E**2 > 2*R*(p + R*M)
    assert om > 1
    assert (2 + 2*R*(1 + Q(d, 100)**2)) / (b - 2*R*v) < Q("1.875")**2


def source(d):
    parent = verify_uniform_mode.cones()
    if sha256(parent.encode()).hexdigest() != (
        "80e6a901c5ab6a56be39efd7a5e0a2b8a2e2427857bebe998863e274e827d053"
    ):
        raise ValueError("Review the upstream incoming cone")
    s = parent[:parent.index("int main(")]
    om, v, b = ROWS[d]
    assert s.count("q(220)") == 1
    s = s.replace("q(220)", f"q({b})")
    if d == 50:
        # First entrance into M < .16 occurs in finite time. Until then
        # still check every inward face, including the full derivative P.
        assert s.count("pmin.l <= .005") == 1
        s = s.replace("pmin.l <= .005", "(pmin.l <= .005 && M.l < .16)")
    return s + f"""
int main() {{
  assert(fegetround() == FE_TONEAREST);
  volatile double half = numeric_limits<double>::min() / 2;
  assert(half > 0 && half + half == numeric_limits<double>::min());
  state_test({d}, {om}, {v}, 44, 48, .37);
  Audit row{{q(94), q(96), q(208), q(111), q(100), q({d}), q(36), q(31), q(21)}};
  return row.run() ? 0 : 1;
}}
"""


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, choices=ROWS)
    args = parser.parse_args()
    flags = [
        "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
        "-ffp-contract=off", "-fno-fast-math", "-frounding-math",
    ]
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "half_cone.cpp"
        exe = src.with_suffix("")
        for d in [args.row] if args.row else ROWS:
            margins(d)
            src.write_text(source(d))
            run(["clang++", *flags, "-I", ROOT, src, "-o", exe], check=True)
            run([exe], check=True)


if __name__ == "__main__":
    main()
