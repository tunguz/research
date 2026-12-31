"""Recompute the reduced simple-cubic pressure by open-box enumeration."""

import argparse
import os
import shlex
import subprocess
import tempfile
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAX_ORDER = 28


def transfer_bytes(sites, order):
    """Size of both packed arrays, counted by defect multiplicities."""
    black, white = (sites + 1) // 2, sites // 2
    words = sum(comb(black, b) * comb(white, w) * max(0, order // 2 + 1 - max(b, w))
                for b in range(black + 1) for w in range(b % 2, white + 1, 2))
    offsets = (1 << (sites - 1)) + 1
    if words >= 1 << 32:
        raise OverflowError("packed transfer offset exceeds 32 bits")
    return 8 * words + 4 * offsets


def bounds():
    """Majorize the even-subgraph coefficients of every allowed box."""
    steps = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    # Fix the first direction +x, then count returns with no cyclic backtrack.
    walks = {(1, 0, 0, 0): 1}
    returns = [0] * (MAX_ORDER + 1)
    for j in range(2, MAX_ORDER + 1):
        new = defaultdict(int)
        for (x, y, z, last), count in walks.items():
            for i, (a, b, c) in enumerate(steps):
                if i == (last ^ 1):
                    continue
                if abs(x + a) + abs(y + b) + abs(z + c) <= MAX_ORDER - j:
                    new[x + a, y + b, z + c, i] += count
        walks = new
        returns[j] = 6 * sum(walks[0, 0, 0, i] for i in range(6) if i != 1)

    # B = exp(90 sum R_j t^j/j), computed by differentiating.
    majorant = [Q(1)]
    for k in range(1, MAX_ORDER + 1):
        majorant.append(90 * sum(returns[j] * majorant[k - j] for j in range(1, k + 1)) / k)
    if max(majorant) >= 2**63:
        raise ArithmeticError("insufficient word size")
    print(f"Maximum coefficient bound through order 28: {max(majorant)} < 2^63", flush=True)
    return majorant[::2]


def square(d):
    """Coefficient of t^(2d) from the square-lattice Onsager series."""
    result = Q((-1) ** (d + 1), d)
    for k in range(1, d + 1):
        # [u^(d-k)] (1-u)^(2k) (1+u)^(-4k), where u = t^2
        j = d - k
        coeff = (-1) ** j * sum(comb(2 * k, a) * comb(4 * k + j - a - 1, j - a)
                                for a in range(j + 1))
        result -= Q(comb(2 * k, k) ** 2, 4 * k) * coeff
    return result


def enumerate_boxes(executable, order, jobs, limits):
    """All series below are stored in u = t^2."""
    degree = order // 2
    zero = (Q(0),) * (degree + 1)

    @lru_cache(maxsize=None)
    def log_box(shape):
        n, m, length = shape
        if n <= 0:
            return zero
        if m * n >= 24:
            print(f"Computing {shape}", flush=True)
        command = [str(executable), *map(str, (length, m, n, order, jobs))]
        p = list(map(int, subprocess.check_output(command, text=True).split()))
        if len(p) != degree + 1 or p[0] != 1 or any(
            not 0 <= x <= limit for x, limit in zip(p, limits)
        ):
            raise ArithmeticError(f"invalid even-subgraph counts for {shape}: {p}")
        # S' = S (log S)'
        log = list(zero)
        for d in range(1, degree + 1):
            log[d] = p[d] - sum(Q(j, d) * log[j] * p[d - j] for j in range(1, d))
        return tuple(log)

    def pressure(dim):
        # Second backward difference in every direction. Keep all orientations.
        shifts = [(e, prod((1, -2, 1)[j] for j in e)) for e in product(range(3), repeat=dim)]
        total = list(zero)
        for sides in product(range(1, degree + 2), repeat=dim):
            lead = sum(sides) - dim
            if lead > degree:
                continue
            weight = list(zero)
            for e, factor in shifts:
                sub = tuple(a - b for a, b in zip(sides, e)) + (1,) * (3 - dim)
                log = log_box(tuple(sorted(sub)))
                for d, coeff in enumerate(log):
                    weight[d] += factor * coeff
            if any(weight[:lead]):
                raise ArithmeticError(f"premature contribution from {sides}")
            total = [x + y for x, y in zip(total, weight)]
        return total

    if pressure(2) != [0] + [square(d) for d in range(1, degree + 1)]:
        raise ArithmeticError("square-lattice control failed")
    print(f"Square-lattice control passed through order {order}", flush=True)
    return pressure(3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, default=12, choices=range(2, MAX_ORDER + 1, 2),
                        help="highest power of t to recompute (default 12)")
    parser.add_argument("--jobs", type=int, default=1, help="threads for large boxes (default 1)")
    parser.add_argument("--memory-only", action="store_true",
                        help="report peak transfer array sizes without compiling or enumerating boxes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.memory_only:
        # Transfer along a longest side. Only the other two sides affect storage.
        limit = args.order // 2 + 3
        size, shape = max((transfer_bytes(n * m, args.order), (n, m, length))
                          for n, m, length in product(range(1, limit), repeat=3)
                          if n <= m <= length and n + m + length <= limit)
        print(f"Order {args.order}, largest transfer {shape}: {size:,} bytes "
              f"({size / 2**30:.3f} GiB) for coefficients and offsets")
        return
    limits = bounds()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "box"
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run([*compiler, "-std=c++17", "-O3", "-pthread", str(HERE / "box.cpp"),
                        "-o", str(exe)], check=True)
        actual = enumerate_boxes(exe, args.order, args.jobs, limits)

    rows = (HERE / "pressure.tsv").read_text(encoding="ascii").splitlines()
    if rows[0] != "n\tf_n" or len(rows) != 1 + MAX_ORDER // 2:
        raise ValueError("malformed pressure.tsv")
    for d, row in enumerate(rows[1:], 1):
        n, coeff = row.split("\t")
        if int(n) != 2 * d:
            raise ValueError(f"expected order {2*d}, found {n}")
        if 2 * d <= args.order:
            print(f"f_{n} = {actual[d]}")
            if actual[d] != Q(coeff):
                raise ArithmeticError(f"mismatch at order {n}, expected {coeff}")
    print(f"All coefficients through order {args.order} agree with pressure.tsv")


if __name__ == "__main__":
    main()
