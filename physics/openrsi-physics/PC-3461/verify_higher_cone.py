"""State, barrier and tangent checks for HIGHER_CONE.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import verify_broader_cone

ROOT = Path(__file__).resolve().parent
# In hundredths, except n (bin denominator), e (in 64ths), and the
# late growth threshold (an exact rational written in decimal).
# d_max: d_min, M, p, n, e, B1, omega_floor, v, b, K, C, aa, bb, g, low, alpha, growth
ROWS = {
    65: (61, 16, 33, 99, 36, 65, 220, 33, 208, 87, 72, 143, 77, 85, 19, 42, ".04"),
    68: (64, 12, 22, 128, 31, 75, 210, 36, 207, 84, 68, 132, 68, 80, 16, 43, ".0025"),
}


def margins(d):
    lower, m, p, n, e, B1, omega_floor, v, b, _, _, _, _, g, _, _, growth = ROWS[d]
    M, p, B1, omega_floor, v, b, g, D = (
        Q(i, 100) for i in (m, p, B1, omega_floor, v, b, g, d)
    )
    E, R = Q(e, 64), Q("1.10")
    loss = B1 * E - Q(".28")
    assert 0 < lower < d and Q(16, n) > M > Q(growth) > 0 and loss > 0
    assert R**2 > Q("1.20") and omega_floor * g > 1
    assert -2 * M - loss * M**2 + b * omega_floor * E**2 > 2 * R * (p + R * M)
    assert 0 < b - 2 * R * v < 3
    assert (2 + loss * M + 2 * R * (1 + D**2 * g)) / (b - 2 * R * v) < 4


def source(d):
    parent = verify_broader_cone.source(62)
    if sha256(parent.encode()).hexdigest() != (
        "8ec9374538b01c13cfd8fad452c8e77ed9a34ead7f8a8c0fa93a34d5ef4eb831"
    ):
        raise ValueError("Review the upstream incoming cone")
    lower, m, _, n, e, B1, omega_floor, v, b, K, C, aa, bb, g, low, alpha, growth = (
        ROWS[d]
    )
    s = parent[: parent.index("  state_test(62,")]
    replacements = {
        "q(211)": f"q({b})",
        "M.l < .04": f"M.l < {growth}",
        "I(q(57).l, dmax.h)": f"I(q({lower}).l, dmax.h)",
        "I t(0, 1.875)": "I t(0, 2)",
    }
    for old, new in replacements.items():
        assert s.count(old) == 1
        s = s.replace(old, new)
    args = ", ".join(f"q({i})" for i in (K, C, aa, bb, g, d, m, low, alpha))
    return (
        s
        + f"""
  state_test({d}, {omega_floor}, {v}, {n}, {e}, q({B1}).l);
  Audit row{{{args}}};
  return row.run() ? 0 : 1;
}}
"""
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, choices=ROWS)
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
        src = Path(tmp) / "higher_cone.cpp"
        exe = src.with_suffix("")
        for d in [args.row] if args.row else ROWS:
            margins(d)
            src.write_text(source(d))
            run(["clang++", *flags, "-I", ROOT, src, "-o", exe], check=True)
            run([exe], check=True)


if __name__ == "__main__":
    main()
