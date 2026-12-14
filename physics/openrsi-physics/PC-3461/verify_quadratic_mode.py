"""Rational margins and three interval replays for QUADRATIC_MODE.md."""

from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
import subprocess
import tempfile

import all_mode

ROOT = Path(__file__).resolve().parent


def margins():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    amin = Q(2401, 16384) ** 2
    assert Q(".0214") < 3 * Q(44628, 131072) - 1 < amin
    assert amin**2 / 10**6 > Q("4.61e-10")
    assert 139 < 3 / amin < 140
    # Angular and slope bounds.
    coarse, fine = Q("2e-5"), Q("2e-6")
    assert Q(4, 81) - coarse / 2 > Q(".04")
    assert min(Q(4, 9) * (1 - Q(".94") ** 2) / 6, Q(4, 9 * 81 * 6)) > 30 * coarse
    assert amin / 3 > Q(1, 256) and Q(11, 4) * 256**2 < 2**21
    assert coarse * 9 < Q(".00019") < Q(".001")
    # Bounds at x=.95 by the small-G energy.
    x = Q(".95")
    err = 500 * coarse / 4
    assert Q(".001") + x * Q(".01") + err * x * x / 2 < Q(".1")
    assert x - Q(".997") * x * x + Q(".01") * x**3 + err * x**4 / 4 < Q(".068")
    assert 1 - Q("1.994") * x + Q(".03") * x * x + err * x**3 < -Q(".82")
    assert Q(".82") ** 2 > 8 * Q(".068")
    assert Q(22, 7) + 5 * Q("1.7") < 12
    assert sum(Q("1.7") ** i / factorial(i) for i in range(9)) > Q(25, 1) / Q("4.75")
    assert Q("2.72") ** 6 < 500
    # Conversion from xi,kappa to the second chart.
    h = Q(1, 128)
    assert Q(8, 9) * (Q(5, 9) + h / 4) < Q(".5")
    assert 4 * (Q(5, 9) + h / 4) < Q("2.24")
    assert 2 * (Q(4, 9) + h / 4) < Q(".9")
    rho = 7 * h + 5 * Q(".00019")
    assert amin**2 > (1 + rho) / 64**2 and fine * (1 + rho) < Q("2.15e-6")
    xi = Q(11, 8 * 32768)
    rho = 7 * xi + 5 * Q("2.15e-6")
    assert rho < Q(".000305") and (1 - rho) > Q(".9998") ** 2
    assert Q(2, 3) / Q(".9998") / Q("1.9998") < Q(".334")
    assert Q(".334") * rho < Q(".000104")
    eta = Q(".334") * Q("13.5") * (Q("2.24") * xi + Q(".9") * Q("2.15e-6"))
    assert eta / (1 - eta / 2) < Q(".0004509")
    assert xi / (1 - rho) + Q("2.25") * Q(".000104") ** 2 < Q(".00004209")
    # Axis sensitivity and elementary functions.
    assert Q(".32") ** 2 - fine * (Q("2.5") / 2 + Q(".68")) > Q(".04") * Q("2.5")
    assert Q(".28") > Q(".89") * Q(5, 16)
    assert Q("1.05") ** 2 > Q("1.1")
    assert -Q(".12") + Q("2.2") * Q("1.98") * Q(5, 16) ** 2 > Q("2.1") * (
        Q(".081") + Q("1.05") * Q(".06")
    )
    assert (2 + Q("2.1") * (1 + Q(".505") * Q(".73"))) / (
        Q("2.2") - Q("2.1") * Q(".38")
    ) < Q("1.875") ** 2
    t = Q(".06") / Q("1.94")
    assert 2 * t**9 / (9 * (1 - t * t)) < Q("1e-13")
    assert 2 * Q(".06") ** 9 / factorial(9) < Q("1e-14")
    length = Q(1, 4 * 10**6)
    assert 18 / (1 - length) < 20
    assert Q(1, 512) + Q(".00001") < Q(".002")
    assert Q("1.9") + 6 * Q(".002") < 2 * (1 - length)
    print("PASS quadratic-mode margins", flush=True)


def cone():
    s = all_mode.cone()
    if (
        sha256(s.encode()).hexdigest()
        != "8430b4c23638dcab4dbdfc76c8cc67b5850f4cde18c3737b86610d551409c7d4"
    ):
        raise RuntimeError("Review the upstream cone before replay")
    for old, new in [
        ("i / 320., (i + 1) / 320.", "i / 160., (i + 1) / 160."),
        ("j = -16; j < 16;", "j = -20; j < 20;"),
        ("b.d1.mag() < 1", "b.d1.mag() < .89"),
        ("D.F.h < 1.06", "D.F.h < 1.1"),
        ("q(230)", "q(220)"),
        ("q(103).h", "q(105).h"),
        ("pmin.l <= .10", "pmin.l <= .005"),
        (
            "q(80), q(50), q(112), q(40), q(73), q(71), q(4), q(13), q(40)",
            "q(80), q(54), q(121), q(45), q(73), q(71), q(6), q(12), q(45)",
        ),
    ]:
        if s.count(old) != 1:
            raise RuntimeError(old)
        s = s.replace(old, new)
    return s


def main():
    margins()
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
    with tempfile.TemporaryDirectory() as temp:
        generated = Path(temp) / "quad_cone.cpp"
        generated.write_text(cone())
        for src in (ROOT / "quadratic_mode.cpp", ROOT / "quadratic_cut.cpp", generated):
            exe = Path(temp) / src.stem
            subprocess.run(["clang++", *flags, "-I", ROOT, src, "-o", exe], check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
