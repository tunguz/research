"""Recompute the finite odd-order upper endpoints from exact Taylor enclosures."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from pathlib import Path

from angular_orders import seed
from odd_extend_jets import enclose

DIGITS = 42
SCALE = 10**DIGITS
FIRST, LAST = 1, 195
HEADER = "order,degree,lower_M,upper_M"


def decimal(n):
    whole, frac = divmod(n, SCALE)
    return f"{whole}.{frac:0{DIGITS}d}"


def exponential(z):
    """Bound exp(z) using the first 12 terms and a geometric remainder."""
    assert 0 < z < Q(1, 10**3)
    t = s = Q(1)
    for j in range(1, 12):
        t *= z / j
        s += t
    return s, s + t * (z / 12) / (1 - z / 13)


def record(n):
    degree = {1: 64, 3: 36, 5: 30, 7: 24, 9: 21, 11: 19}.get(
        n, 15 if n < 25 else 10 if n < 45 else 7
    )
    lo, hi = (Q(int(x.p), int(x.q)) for x in enclose(n, degree))
    assert (
        {1: 80, 3: 102, 5: 117, 7: 129, 9: 137}.get(n, 140)
        < (n + 3) ** 9 * lo
        <= (n + 3) ** 9 * hi
        < 200
    )
    if n == 1:
        assert Q("80.81") < 4**9 * lo <= 4**9 * hi < Q("80.82")
    if n == 3:
        assert Q("102.19") < 6**9 * lo <= 6**9 * hi < Q("102.20")
    if n == 5:
        assert Q("117.78") < 8**9 * lo <= 8**9 * hi < Q("117.79")
    a = int(SCALE * seed(n) * exponential(lo)[0])
    b = 1 + int(SCALE * seed(n) * exponential(hi)[1])
    assert seed(n) < Q(a, SCALE) < Q(b, SCALE) < seed(n + 1)
    assert b - a < 10 ** (DIGITS - 27)
    return f"{n},{degree},{decimal(a)},{decimal(b)}"


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument(
        "--record", type=Path, help="write a new table instead of comparing"
    )
    args = parser.parse_args()
    orders = list(range(FIRST, LAST + 1, 2))
    with ProcessPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(record, reversed(orders)))
    data = ("\n".join([HEADER, *reversed(rows)]) + "\n").encode("ascii")
    if args.record:
        with args.record.open("xb") as out:
            out.write(data)
    else:
        expected = Path(__file__).with_name("odd_maxima.csv").read_bytes()
        if expected != data:
            raise ValueError(
                "Recomputed maximum enclosures differ from the stored table"
            )
    print(
        "PASS exact rational enclosures for",
        len(rows),
        "odd orders",
        FIRST,
        "through",
        LAST,
    )


if __name__ == "__main__":
    main()
