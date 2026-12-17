"""Test the ratio b/g at a hypothetical nonpositive crossing. See band_ratio.md."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import band_axis
import band_lower
from band_axis import bern, coeffs, GRID
from core_graph import replay
from halfline_vertex import compile_cpp, sub


def raw(upper=False):
    s = band_lower.bottom()
    s = sub(s, "if(j==4)P=I(17./64,1./64);", "assert(j>=4 && j<=7);")
    test = "( (1-g)*(2*P-1.5*g)-D ).lo()>0"
    if upper:
        test = "( (1-g)*(2*P-4*g)-D ).hi()<0 || (g.hi()<=7./32 && P.lo()>=7./16)"
    s = sub(
        s,
        "if (D.hi()<.125",
        "if ( (g.lo()>=7./32 && P.hi()<=5./16) || (g.lo()>=5./16 && P.hi()<=3./8) || (P-g).hi()<=1./32 || "
        + test
        + " || (g.lo()>=5./32 && P.hi()<=9./32) || D.hi()<.125",
    )
    return sub(s, "constexpr double q=1./512;", "constexpr double q=1./2048;")


def half():
    s = band_lower.bottom()
    s = sub(s, "if(j==4)P=I(17./64,1./64);", "assert(j==4 || j==5);")
    s = sub(
        s,
        "if (D.hi()<.125",
        "if ( ( (1-g)*(2*P-g)-D ).lo()>0 || (g.lo()>=5./32 && P.hi()<=9./32) || D.hi()<.125",
    )
    return sub(s, "constexpr double q=1./512;", "constexpr double q=1./2048;")


def axis():
    s = band_axis.near()
    s = sub(
        s,
        "  assert(power>=5 && power<=7 && n>=30 && n<=47);",
        "  assert(power>=1&&power<=3&&n>=24&&n<=37);",
    )
    s = sub(s, "g(3*t,t)", "g((power+.5)/32.,1./64)")
    s = sub(s, "Y.lo()>.375", "Y.lo()>.3125 || ((1-g)*(2*Y-1.5*g)-M).lo()>0")
    s = sub(s, "st=I(.75,.0078125);", "st=I(.75,.015625);")
    return sub(s, "double t=ldexp(.5,-power);", "")


def axis_check(exe, key):
    # A box rejected already at the axis need not take any Taylor step.
    result = run([exe, *map(str, key)], capture_output=True, text=True)
    lines = result.stdout.strip().splitlines()
    if (
        result.returncode
        or not lines
        or any(not t.startswith("log ") for t in lines[:-1])
    ):
        raise RuntimeError((key, result.stdout, result.stderr))
    data = lines[-1].split()
    if (
        data[::2] != "power exponent cells good excluded steps depth".split()
        or len(data) != 14
    ):
        raise RuntimeError(result.stdout)
    i, n, c, u, v, k, d = map(int, data[1::2])
    if (n, i) != key or c + 1 != 2 * (u + v) or c < 1 or min(u, v, k, d) < 0:
        raise RuntimeError(result.stdout)
    return Counter(cells=c, good=u, excluded=v, steps=k), d


def proof(i):
    a, b, c, h, k, l = GRID[12 * i + 4]
    g = Q(2 * i + 1, 64)
    p = Q(9, 32)
    # C=55/32 g²+23/8 g(P-g/2-1/4)+11/4(P-g/2-1/4)²
    # =31/32 g²+1/8 g(P-1/4)+11/4 (P-1/4)²
    v = p - Q(1, 4)
    A, B, C = Q(31, 32), Q(1, 8), Q(11, 4)
    L = {
        (0, 0): g + p + a - Q(3, 4) - A * g * g - B * g * v - C * v * v,
        (1, 0): 1 + b - 2 * A * g - B * v,
        (0, 1): 1 + c - B * g - 2 * C * v,
        (2, 0): h - A,
        (1, 1): k - B,
        (0, 2): l - C,
    }
    vals = bern(coeffs(L, -Q(1, 64), -Q(1, 32), Q(1, 32), Q(1, 16)))
    return max(map(abs, vals)) + Q(1, 2048)


def groups():
    allkeys = [
        (i, j, 1)
        for i in range(1, 11)
        for j in range(4 if i < 7 else 5 if i < 10 else 6, 8)
    ]
    assert len(allkeys) == 35
    assert Q(19, 40) - Q(7, 32) < Q(17, 64)
    assert Q(1, 2) - Q(3, 2) * Q(5, 32) == Q(17, 64)
    assert 2 * Q(5, 32) * Q(27, 32) < Q(17, 64)
    assert 2 * (1 - Q(9, 17)) * Q(5, 16) * Q(11, 16) == Q(55, 272) < Q(13, 64)
    near = [1]
    axis_keys = []
    for i in near:
        assert proof(i) < Q(1, 64)
        first, last = 30 - 2 * i, 40 - 2 * i
        assert Q(first, 128) == Q(1, 4) - Q(i + 1, 64)
        assert Q(last, 128) == Q(5, 16) - Q(i, 64)
        axis_keys.extend((n, i) for n in range(first, last))
    # At the lower end, only j=4, i<=6 requires a flow for b/g <= 1/2.
    # Extra tests on i=4,5,6,7,10 also cover b/g <= 3/4 there.
    result = {
        "upper": allkeys,
        "half": [(i, 4, 1) for i in (2, 3)],
        "lower": [(i, 4, 1) for i in (4, 5, 6)]
        + [(5, 5, 1), (6, 5, 1), (7, 5, 1), (10, 6, 1)],
        "axis": axis_keys,
    }

    # Check the union of interval and exact lower bounds on all retained tiles.
    proved = band_lower.algebra()
    for i, j, mode in result["half"] + result["lower"]:
        assert mode == 1 and (i, j, mode) in allkeys
        proved[i, j] = max(
            proved[i, j], Q(1, 2) if (i, j, mode) in result["half"] else Q(3, 4)
        )
    for i in near:
        proved[i, 4] = Q(3, 4)
    for i, j, _ in allkeys:
        r = proved[i, j]
        assert r >= Q(1, 2)
        if i in (1, 4, 5, 6, 7, 10):
            assert r >= Q(3, 4)
        if i in (8, 9):
            assert r >= (Q(9, 17) if j == 5 else Q(3, 4))
    return result


def main():
    codes = {"lower": raw(), "upper": raw(True), "axis": axis(), "half": half()}
    hashes = {
        "lower": "f027d611afb710dbac914c559f8065c8596de0bb6d4f82d83620fea46366be9d",
        "upper": "a3656196c6c22ab2279e57c45b0fb26ea38d058f1d344d619532b8d12c23df0c",
        "axis": "b690becb55ed1ccd8d88901a41df19528cd01abd8a06f292bcc88356c4835984",
        "half": "b7a136021e83f1172a90948c1dafb5d3fa0ff5aab4782d19cb8c0faed7ec9421",
    }
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--part", choices=[*codes, "algebra"])
    parser.add_argument("--source", choices=list(codes))
    opt = parser.parse_args()
    if not __debug__ or opt.jobs < 1:
        parser.error("Enable assertions and use a positive worker count")
    for name, code in codes.items():
        if sha256(code.encode()).hexdigest() != hashes[name]:
            raise RuntimeError("Review the changed " + name + " solver")
    if opt.source:
        print(codes[opt.source], end="")
        return
    tiles = groups()
    print(
        "PASS exact coverage",
        {name: len(keys) for name, keys in tiles.items()},
        flush=True,
    )
    with TemporaryDirectory() as folder:
        for name, keys in tiles.items():
            if opt.part and opt.part != name:
                continue
            exe = Path(folder) / name
            cpp = exe.with_suffix(".cpp")
            cpp.write_text(codes[name])
            compile_cpp(cpp, exe)
            print(name, flush=True)
            replay(
                exe, keys, opt.jobs, axis_check if name == "axis" else band_lower.check
            )


if __name__ == "__main__":
    main()
