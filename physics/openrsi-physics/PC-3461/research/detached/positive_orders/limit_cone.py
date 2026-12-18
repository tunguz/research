"""Rational Bernstein proof for the positive order-one middle segment."""

from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from zero_slope_cone import jac, positive

if not __debug__:
    raise RuntimeError("Enable assertions to run the cone proof.")


def read_header(name):
    source = (HERE / name).read_text()
    matrices = []
    for label, body in re.findall(
        r"constexpr int (C\d)\[5\]\[5\] = (\{[\s\d,{}-]+\});", source
    ):
        assert label == "C" + str(len(matrices))
        rows = re.findall(r"\{([^{}]+)\}", body)
        matrix = tuple(tuple(map(F, row.split(","))) for row in rows)
        assert len(matrix) == 5 and all(len(row) == 5 for row in matrix)
        assert matrix == tuple(zip(*matrix))
        matrices.append(matrix)
    return tuple(matrices)


def combination(weights, matrices):
    assert len(weights) == len(matrices)
    return tuple(
        tuple(sum(w * x[i][j] for w, x in zip(weights, matrices)) for j in range(5))
        for i in range(5)
    )


def gap(t, g, a, u, v, after, forms, rate):
    # t=1/b and z=max(0,-V). The two sides of the node are tested
    # separately, with their own one-sided value of the derivative.
    z = -v if after else F(0)
    dz = 10 * t * u + F(3, 2) * z if after else F(0)
    dt = -t / 2 + (6 * g - 2) * t**3
    d = jac(t, t * t, g, a, u, v)
    n = len(forms)
    m = combination((1, z, 10 * t - F(19, 5))[:n], forms)
    dm = combination((0, dz, 10 * dt)[:n], forms)
    md = tuple(
        tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*d)) for row in m
    )
    return tuple(
        tuple(md[i][j] + md[j][i] + dm[i][j] - rate * m[i][j] for j in range(5))
        for i in range(5)
    )


def bernstein(values):
    # Invert evaluation at equally spaced points of degrees 0,2,3.
    a, b = values[0], values[-1]
    if len(values) == 1:
        return (a,)
    if len(values) == 3:
        return a, combination((F(-1, 2), 2, F(-1, 2)), values), b
    assert len(values) == 4
    p = (F(-5, 6), F(3), F(-3, 2), F(1, 3))
    return a, combination(p, values), combination(p[::-1], values), b


def check_interpolation():
    """Recover the unit coefficient vector for each Bernstein polynomial."""
    for n in (2, 3):
        points = [F(i, n) for i in range(n + 1)]
        for k in range(n + 1):
            values = [
                ((comb(n, k) * t**k * (1 - t) ** (n - k),) * 5,) * 5 for t in points
            ]
            for i, coefficient in enumerate(bernstein(values)):
                assert all(x == int(i == k) for row in coefficient for x in row)


# name -> (header, rate, lower G, upper U, upper V, upper z, lower j,
#          lower A coefficient, right b cutoff, left b cutoff, extra panels)
PARAMETERS = {
    "baseline": (
        "limit_cone.hpp",
        ".56",
        ".60",
        ".14",
        ".42",
        "1",
        "4",
        "5/26",
        "2.6",
        "2.4",
        4,
    ),
    "wide": (
        "limit_wide.hpp",
        ".30",
        ".78",
        ".16",
        ".47",
        "2",
        "3.6",
        ".14",
        "2.4",
        "2.4",
        0,
    ),
    "joint": (
        "limit_joint.hpp",
        ".40",
        ".64",
        ".16",
        ".47",
        "1.9",
        "3.6",
        ".14",
        "2.5",
        "2.35",
        2,
    ),
    "extended": (
        "limit_extended.hpp",
        ".40",
        ".65",
        ".17",
        ".50",
        "2",
        "3.5",
        ".16",
        "2.35",
        "2.35",
        0,
    ),
}


def verify(name):
    check_interpolation()
    if isinstance(name, bool):
        name = "wide" if name else "baseline"
    data = PARAMETERS[name]
    forms = read_header(data[0])
    tdegree = len(forms)
    assert tdegree == (2 if name == "baseline" else 3)
    rate, gmin, umax, vmax, zmax, jmin, alower, br, bl = map(F, data[1:-1])
    extra = data[-1]
    assert F("2.83") > br >= bl and (br == bl) == (extra == 0)
    panels = [(F(100, 283), 1 / br, (gmin, F(1)), alower)]
    if extra:
        grid = [1 / br + F(i, extra) * (1 / bl - 1 / br) for i in range(extra + 1)]
        for l, h in zip(grid, grid[1:]):
            panels.append((l, h, (gmin, (l**-2 + 4) / 12), F(0)))
    pivots = []
    for low, high, warps, amin in panels:
        tgrid = [low + F(i, tdegree) * (high - low) for i in range(tdegree + 1)]
        for g, top_a, top_u in product(warps, (0, 1), (0, 1)):
            for after, vgrid in (
                (False, (F(0),)),
                (False, (vmax,)),
                (True, (F(0), -zmax / 2, -zmax)),
            ):
                vals = []
                for v in vgrid:
                    a = F(".17") if top_a else min(amin * v, F(0))
                    u = umax if top_u else min(v / jmin, F(0))
                    vals.append(
                        bernstein(
                            [gap(t, g, a, u, v, after, forms, rate) for t in tgrid]
                        )
                    )
                for column in zip(*vals):
                    for m in bernstein(column):
                        pivots.append(positive([list(row) for row in m]))
    assert len(pivots) == (extra + 1) * 8 * 5 * (1 + tdegree)
    print(
        "PASS",
        name,
        len(pivots),
        "strict matrix inequalities, minimum pivot",
        min(pivots),
    )


if __name__ == "__main__":
    for label in PARAMETERS:
        verify(label)
