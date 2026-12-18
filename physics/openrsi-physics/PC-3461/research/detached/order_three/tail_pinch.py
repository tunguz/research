"""Check the high-warp exclusion after two mode zeros. See tail_pinch.md."""

from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

import sympy as sp

from middle import FLAGS, constants as middle_constants

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions.")


def constants():
    middle_constants()
    E = Q(1, 2**11)
    H = Q(".94")
    S = Q(".15")
    m0 = Q(".082")
    assert H < 1 - E and Q(0.94) <= H
    assert Q(0.15) < S < Q(0.15) + Q(1, 2**55)
    assert Q(0.075) < Q(".075")
    assert Q(13, 128) ** 3 > 2 * E and Q(86, 128) > Q(2, 3)
    assert 48 * Q(1, 32) + 5 * Q(1, 2) == 4
    assert m0 < S < Q(3, 4) < H
    for m in [m0, S, H]:
        assert m**3 * (1 - m) > E
    a0 = Q("1.16")
    assert 3 * a0 > 3 and 3 * a0**2 > 4
    c = Q(".075")
    assert (6 + 7 * a0 - 7 * c) ** 2 < 98 * (2 + c * c / 2)
    assert 7 * S + c == Q(9, 8)
    assert 4 * Q(9, 8) ** 2 > 5
    assert 1 + Q(9, 8) ** 2 > 9 * S
    assert 2 - 6 * S == Q("1.1") and Q("3.8") * S < Q(".6")
    assert (1 + Q(9, 8) ** 2 / Q("2.2")) ** 13 < (S / m0) ** 10
    assert 2 * E / S**3 < Q(4, 3) and Q(1, 8) / H**3 < Q(4, 3)
    assert 2 * E / H**3 < Q(".0012") < Q(".003") / 2
    assert 24 * H - 16 > 3
    assert Q("32.5") - 35 * H + Q(35, 16) * Q(".054") < 0
    b = sp.Symbol("b")
    k = b * (8 - b * b) / (3 * (1 + b * b))
    assert (
        sp.cancel(
            6 * (1 + b * b) / 9
            - 4
            - b * b / 4
            + 3 * b * k / 2
            + 3 * k * k / 4
            - (8 - b * b) * (4 * b * b - 5) / (12 * (1 + b * b) ** 2)
        )
        == 0
    )
    a, z, r, L, G = sp.symbols("a z r L G")
    t = a + z
    F = r * t - a * a + a * z - z * z
    assert sp.expand(F - ((r + 3 * a) * t - t * t - 3 * a * a)) == 0
    assert (
        sp.expand(4 * F - (r * r + 6 * r * a - 3 * a * a - (r + a - 2 * z) ** 2)) == 0
    )
    X = r - 3 * a
    rs = 6 * G - 2 - r * r / 2
    As = 2 * G - 2 + L - r * a / 2
    assert sp.expand(rs - 3 * As - (4 - 3 * L - r * X / 2)) == 0
    print("PASS low excursion, first rise and high Sturm potential")


def replay():
    with tempfile.TemporaryDirectory(prefix="three-pinch-") as directory:
        executable = Path(directory) / "pinch"
        subprocess.run(
            ["clang++", *FLAGS, str(HERE / "tail_pinch.cpp"), "-o", str(executable)],
            check=True,
        )
        result = subprocess.check_output([str(executable)], text=True).strip()
    assert result == (
        "PASS 1118 squares, 65386 leaves, 34003 bounds, 1698 escapes, 28244 growth, 1441 rise, 491939 states, depth 5"
    ), result
    print(result)


if __name__ == "__main__":
    constants()
    replay()
