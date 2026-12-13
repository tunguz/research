"""Orbit representatives for the 3 by 3 arrays of edge counts."""

from concurrent.futures import ThreadPoolExecutor
from itertools import permutations, product
from os import environ
from subprocess import check_output
import sys


def lists(exception):
    # The exceptional table is (0,0). Only permute groups 1,2 then.
    perm = [p for p in permutations(range(3)) if not exception or p[0] == 0]
    for suffix in product(range(4), repeat=9 - int(exception)):
        t = ((-1,) + suffix) if exception else suffix
        rows = [t[i : i + 3] for i in range(0, 9, 3)]
        cols = list(zip(*rows))
        if any(row.count(3) > 1 for row in rows + cols):
            continue
        if exception and (3 in rows[0] or 3 in cols[0]):
            continue
        if rows[1:] != sorted(rows[1:], reverse=True):
            continue
        if not exception and rows[0] < rows[1]:
            continue

        def image(p):
            x = [tuple(r[j] for j in p) for r in rows]
            return x[: int(exception)] + sorted(x[int(exception) :], reverse=True)

        if any(image(p) > rows for p in perm):
            continue
        yield "".join("*" if x < 0 else str(x) for x in t) + "\n"


def verify(lines):
    out = check_output([sys.argv[1]], input="".join(lines), text=True)
    n, c, p = map(int, out.split())
    if n != len(lines):
        raise RuntimeError("missing cases")
    return n, c, p


if __name__ == "__main__":
    workers = int(environ.get("WORKERS", "4"))
    for mode in (False, True):
        data = list(lists(mode))
        with ThreadPoolExecutor(workers) as pool:
            results = list(pool.map(verify, (data[t::workers] for t in range(workers))))
        totals = tuple(map(sum, zip(*results)))
        expected = [(3792, 42039799, 95041), (4347, 103320712, 280119)]
        if totals != expected[int(mode)]:
            raise RuntimeError(f"unexpected enumeration counts {totals}")
        print(
            "PASS ternary arrows in core",
            int(mode),
            "arrays / cores / joint checks",
            totals,
            flush=True,
        )
