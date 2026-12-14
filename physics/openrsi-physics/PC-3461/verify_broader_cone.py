"""State, barrier and tangent checks for BROADER_CONE.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import verify_half_cone

ROOT = Path(__file__).resolve().parent
# All constants in hundredths except n (bin denominator) and e (in 64ths).
# d_max: d_min, M, p, n, e, B1, omega_floor, v, b, K, C, aa, bb, g, low, alpha
ROWS = {
    54: (48, 40, 84, 38, 52, 44, 255, 26, 216, 91, 85, 187, 95, 94, 29, 28),
    58: (53, 32, 62, 47, 47, 48, 243, 29, 214, 90, 78, 168, 86, 92, 24, 34),
    60: (57, 23, 51, 64, 42, 53, 237, 30, 211, 88, 73, 158, 77, 90, 22, 37),
    62: (57, 21, 43, 64, 40, 56, 230, 31, 211, 88, 76, 154, 83, 90, 22, 40),
}


def margins(d):
    lower, m, p, n, e, B1, omega_floor, v, b, _, _, _, _, g, _, _ = ROWS[d]
    M, p, B1, omega_floor, v, b, g, D = (
        Q(i, 100) for i in (m, p, B1, omega_floor, v, b, g, d)
    )
    E, R = Q(e, 64), Q("1.10")
    loss = B1 * E - Q(".28")
    assert 0 < lower < d and Q(16, n) > M and loss > 0
    assert R**2 > Q("1.20") and omega_floor * g > 1
    assert -2 * M - loss * M**2 + b * omega_floor * E**2 > 2 * R * (p + R * M)
    assert 0 < b - 2 * R * v < 3
    assert (2 + loss * M + 2 * R * (1 + D**2 * g)) / (b - 2 * R * v) < Q("1.875") ** 2


def source(d):
    parent = verify_half_cone.source(50)
    if sha256(parent.encode()).hexdigest() != (
        "be859b296289197d7cb40624d1772e1607f56001738aac5690e6e186d6d09a8c"
    ):
        raise ValueError("Review the upstream incoming cone")
    lower, m, _, n, e, B1, omega_floor, v, b, K, C, aa, bb, g, low, alpha = ROWS[d]
    s = parent[: parent.index("  state_test(50,")]
    replacements = {
        "q(222)": f"q({b})",
        "M.l < .16": "M.l < .04",
        "I(0, dmax.h)": f"I(q({lower}).l, dmax.h)",
        "l < 80; l++": "l < 160; l++",
        "dv * l, 8000": "dv * l, 16000",
        "dv * (l + 1), 8000": "dv * (l + 1), 16000",
        # The rational parametrization on [-1,1] covers one semicircle.
        "turn < 4; turn++": "turn < 4; turn += 2",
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
        src = Path(tmp) / "broader_cone.cpp"
        exe = src.with_suffix("")
        for d in [args.row] if args.row else ROWS:
            margins(d)
            src.write_text(source(d))
            run(["clang++", *flags, "-I", ROOT, src, "-o", exe], check=True)
            run([exe], check=True)


if __name__ == "__main__":
    main()
