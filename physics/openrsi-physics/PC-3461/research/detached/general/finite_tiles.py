"""Additional closed rectangles for finite_transport.md. No fitted data are trusted."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from csv import DictReader
from fractions import Fraction as Q
from hashlib import sha256
from math import isfinite
from pathlib import Path
from tempfile import TemporaryDirectory

import finite_transport as f

HERE = Path(__file__).resolve().parent


def build(folder, frame):
    code = f.source()
    assert sha256(code.encode()).hexdigest() == (
        "3bf53952d61d3d4e8b8d1cb5c9efeb07f1939f136472c2438df682e2033cdf24"
    )
    # For the outer intervals it suffices to exclude K < K_e.
    # A negative radial velocity below -.75 implies r < -2 in halfline_order.
    for old, new in (
        ("11./32", "343./1024"),
        ("i<=340", "i<=1400"),
        ("i<340", "i<1400"),
        (
            "if(v.state()[4].hi()<0)",
            "if(v.state()[4].hi()<0 || v.state()[0].hi()<-.75)",
        ),
    ):
        code = f.hv.sub(code, old, new)
    if frame != "base":
        # These numerical choices affect wrapping only. frame() always checks
        # the inverse and bounds the complete change of basis from prop to q.
        perm, norm, dot = {
            "upper": ("032541", ".1", "1.1"),
            "tip": ("302514", ".16", ".35"),
        }[frame]
        assert sorted(perm) == list("012345")
        cols = ",".join("prop[" + i + "]" for i in perm)
        code = f.hv.sub(
            code,
            "  chooseFrame(q);",
            "  if(u.t==0)q={" + cols + "};\n  chooseFrame(q);",
        )
        code = f.hv.sub(code, "l < .8)", "l < " + norm + ")")
        code = f.hv.sub(code, "abs(a) > .35", "abs(a) > " + dot)
    path = Path(folder) / (frame + ".cpp")
    path.write_text(code)
    f.hv.compile_cpp(path, path.with_suffix(""))
    return path.with_suffix("")


def certify(arg):
    f.ctx.prec = 112
    exe, row = arg
    i, j, x, l, a, h, r, t = (
        int(row[key]) for key in "i j x l h_factor h r cut".split()
    )
    q = tuple(float(row[key]) for key in "g P d b c".split())
    assert all(map(isfinite, q)) and row["sign"] in ("+", "-")
    assert 0 < t <= 171 and 9 < l <= 34 and a > 0
    rx, ry, rt = rad = (2.0**-x, 2.0**-x, 2.0**-l)
    assert 0 < rx < a * 2.0**-h and 0 < rt < 2.0**-r
    f.geometry(q, *rad, row["sign"], extended=True)
    g, p, d, b, c = map(f.A, q)
    G = g * (1 + f.around(rx) / 2)
    P = p + f.around(ry)
    assert i < G * 32 < i + 1 and j < P * 16 < j + 1
    if row["frame"] == "tip":
        D = d + b * f.around(rx) + c * f.around(ry) + f.around(rt)
        assert f.A(".04388875") < 2 * G * P * D < f.A(".04388880")
    chart = (*q, a * 2.0**-h, 2.0**-r, 8 * t)
    data = next(f.forward(exe, [chart]))
    bound = f.check(chart, data[8 * t], rad)
    assert bound is not None and bound < 82
    if row["frame"] != "tip":
        assert bound < 80
    count = f.bracket(exe, q, rx, ry, l)
    return (i, j), -(-1000 * bound // 1), count


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Enable assertions and use a positive job count")

    def K(m):
        return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)

    assert (
        Q(".04388928")
        < K((1 + Q(81, 1024) ** 2) / 3)
        < Q(".04388929")
        < K(Q(343, 1024))
    )
    with (HERE / "finite_tiles.tsv").open() as stream:
        rows = list(DictReader(stream, delimiter="\t"))
    assert len(rows) == 36 and Counter(r["sign"] for r in rows) == {"+": 18, "-": 18}
    assert Counter(r["frame"] for r in rows) == {"base": 33, "upper": 1, "tip": 2}
    # Upper bound on area by the sum, allowing intersections.
    area = Q(19, 128) * Q(2, 65536) * Q(5, 64) + Q(11, 64) * Q(1, 16384)
    area += sum(Q(float(z["g"])) * Q(2) ** (1 - 2 * int(z["x"])) for z in rows)
    assert area < Q("0.00001086")
    assert area * 100 < Q(".0143") * Q(".3023") * Q(".252")
    # Compare only the *names* of the tiles with the numerical survey.
    # No input from that survey is used to certify a rectangle.
    with (HERE / "finite_probe.csv").open() as stream:
        tiles = {
            (int(float(z["g"]) * 32), int(float(z["P"]) * 16))
            for z in DictReader(stream)
        }
    assert len(tiles) == 34
    with TemporaryDirectory() as folder:
        exes = {frame: build(folder, frame) for frame in ("base", "upper", "tip")}
        with ProcessPoolExecutor(args.jobs) as pool:
            out = list(pool.map(certify, ((exes[r["frame"]], r) for r in rows)))
    assert {pair for pair, _, _ in out[:34]} == tiles
    for mode in ("base", "upper", "tip"):
        group = [v for r, v in zip(rows, out) if r["frame"] == mode]
        print(
            "PASS",
            mode,
            len(group),
            "max |k| (thousandths)",
            max(v[1] for v in group),
            "collar steps",
            sum(v[2] for v in group),
        )


if __name__ == "__main__":
    main()
