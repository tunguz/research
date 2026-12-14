"""Exact numerical margins and the two interval replays in SCALED_MODE.md."""

from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent


def margins():
    if not __debug__:
        raise RuntimeError("assertions required")
    small, large = Q("1e-6"), Q("1e-5")
    a0 = Q(".0077")
    assert a0 < 3 * Q(11007, 32768) - 1 < Q(19, 64)**4
    assert a0**3 / 3000000 > Q("1.5e-13")
    assert Q("3.3015058401e-12") < Q(2401, 16384)**6 / 3000000 < Q("3.3015058402e-12")
    # Section 1. Exclude g >= 1/3 and r <= a/3.
    assert Q(4, 81) - large / 4 > 2 * Q(".02")
    assert min(Q(4, 9) * Q(".02") / 2, Q(4, 9 * 81 * 6)) > 30 * large / 2
    x = Q(".95")
    err = Q(".038")
    assert 30000 * large / 8 < err
    assert x - Q(".997")*x*x + Q(".01")*x**3 + err*x**4/4 < Q(".068")
    assert 1 - Q("1.994")*x + Q(".03")*x*x + err*x**3 < -Q(".82")
    assert Q(".82")**2 > 8 * Q(".068")
    # Section 2. Both exclusions and the conversion to b and mu.
    coarse, narrow = Q(5, 16384), Q(11, 8388608)
    assert 27 * large < coarse and Q("1.24")*small < narrow
    assert (1 + 19*Q(1, 128) + 3*coarse)**3 < Q("1.24")**2
    assert Q(4, 9) + Q(1, 4*128) < Q(".447")
    error = 19 * Q(1, 2**18) + 3*narrow
    assert error < Q(".000077")
    # 1/sqrt(1-error) < 1.00004, 1/sqrt(1+error) > 0.99996.
    assert (1-error)*Q("1.00004")**2 > 1 > (1+error)*Q(".99996")**2
    assert Q(2, 3)*Q(".00004") < Q(".00003")
    assert Q(1, 2**18)/(1-error) + Q("2.25") * Q(".00003")**2 < Q("4e-6")
    assert Q(64, 54)**2 * (1 + Q("1.2")*100/640) < 2
    # Section 3. Fixed direction and initial weights.
    assert Q(".9") < (6-4*Q(".335"))*Q(".248") - 2*Q(".335")**2 - Q(".001")
    assert Q(".32")**2 - (Q("2.5")/4 + Q(".68")/2)*small > Q(".04")*Q("2.5")
    assert 25*(Q("2.5")/2 + Q(".68")) < 100
    w0 = Q(1, 65536)
    assert 1 + w0 * Q("4.8") / a0 < Q("1.2")
    assert 100 + w0 * (5*Q("4.8") + 664) / a0 < 160
    assert Q("1.001")*w0/(10*a0) < Q(".015")**2
    assert Q("1.2")**2 + (Q(".015")*Q("4.8"))**2 < 2
    assert 160**2 + (Q(".015")*(664+6*Q("4.8")))**2 < 2*200**2
    # Section 4. Bound both exponential factors by the geometric series.
    ell = Q(1, 8*3000000)
    assert Q("2.75")/(1-2*ell) < Q("2.751")
    assert Q(".447")/(1-2*ell) < Q(".448")
    assert 18/(1-ell) / 3000000 < large
    assert Q("2.7")/(1-ell) / 3000000 < small
    print("PASS scaled-mode margins", flush=True)


def main():
    margins()
    flags = ["-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
             "-ffp-contract=off", "-fno-fast-math", "-frounding-math"]
    with tempfile.TemporaryDirectory() as directory:
        for name in ["scaled_mode", "scaled_mode_cut"]:
            exe = Path(directory) / name
            subprocess.run(["clang++", *flags, ROOT / (name + ".cpp"), "-o", exe],
                           check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
