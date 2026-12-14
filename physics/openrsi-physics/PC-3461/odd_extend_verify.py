"""Reproduce the finite phase, chart, Hessian and peak bounds of ODD_EXTEND.md."""

from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path

import odd_extend_bounds as bounds
import odd_extend_jets as jets


def check(l):
    radius = jets.radius(l)
    d, hmin, hmax, drift = jets.check_hessian(l)
    K, S, ratio, delta = bounds.chart(l)
    assert K < 100
    row = [
        str(l),
        str(d),
        str(1000000 * radius),
        str(int(10000 * hmin)),
        str(int(10000 * hmax) + 1),
    ]
    if l % 2 == 0:
        lo, hi = (jets.frac(a) * l**9 for a in jets.enclose(l - 3, 4))
        assert 140 < lo < hi < 200
        row.extend([str(int(lo * 100000)), str(int(hi * 100000) + 1)])
    else:
        row.extend(["0", "0"])
    return " ".join(row), K, S, ratio, delta


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument(
        "--record", type=Path, help="Save the per-degree enclosures to a new file"
    )
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    bounds.common()
    table = bounds.basis.bounds()
    degrees = range(bounds.FIRST, bounds.LAST + 1)
    print("PASS common inequalities and exact Jacobi basis checks", flush=True)
    conf = {}
    for l in degrees:
        s, rad, diag = bounds.confinement(l, table)
        assert rad < Q(".99999") * jets.radius(l)
        conf[l] = s, rad, diag
    print(
        "PASS spectral confinement for orders",
        degrees[0] - 3,
        "through",
        degrees[-1] - 3,
        "at both parities",
    )
    print(
        "Upper bounds on sigma and parameter radius",
        max(v[0] for v in conf.values()),
        max(v[1] for v in conf.values()),
    )
    print(
        "Minimum diagonal coefficient on retained slabs",
        min(v[2] for v in conf.values()),
        flush=True,
    )
    with ProcessPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(check, degrees))
    assert len(rows) == 184
    record = "".join(row[0] + "\n" for row in rows)
    nums = [list(map(int, row[0].split())) for row in rows]
    print(
        "PASS projected chart and slope tests, upper bound on |Gamma|/R^2",
        max(row[1] for row in rows),
    )
    print("PASS negative Hessians, Taylor degrees", sorted(set(row[1] for row in nums)))
    print(
        "Curvature bounds times 10^4",
        min(row[3] for row in nums),
        max(row[4] for row in nums),
    )
    print(
        "PASS 92 strict gain bounds from degree four, times 10^5",
        min(row[5] for row in nums if row[0] % 2 == 0),
        max(row[6] for row in nums),
    )
    print("Table SHA-256", sha256(record.encode()).hexdigest())
    if args.record:
        with args.record.open("x") as out:
            out.write(record)


if __name__ == "__main__":
    main()
