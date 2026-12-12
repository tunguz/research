#!/usr/bin/env python3
"""Certify the H51 parameter partition using rational outer bounds on necessary marginal cones."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import isqrt
from pathlib import Path


SCALE = 1 << 32
UNIT = (SCALE, SCALE)
ROOT_WIDTHS = ((5, 12), (1, 3), (5, 12), (1, 1))
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
GRADES = ("all_states_empty", "I3_empty_only", "unresolved")


def ceil_div(n, d):
    return -((-n) // d)


def positive_product(a, b):
    return (a[0] * b[0] // SCALE, ceil_div(a[1] * b[1], SCALE))


def square(a):
    lo, hi = a
    minimum = 0 if lo <= 0 <= hi else min(lo * lo, hi * hi)
    return minimum // SCALE, ceil_div(max(lo * lo, hi * hi), SCALE)


@lru_cache(maxsize=None)
def half_angle(axis, index, level):
    """Outward enclosures of cos and sin on one dyadic cell, in units of 1/SCALE."""
    width_num, width_den = ROOT_WIDTHS[axis]
    den = width_den << level
    n0 = index * width_num
    n1 = (index + 1) * width_num

    def pair(n):
        return den * den - n * n, 2 * n * den, den * den + n * n

    c0, s0, d0 = pair(n0)
    c1, s1, d1 = pair(n1)
    return (
        (c1 * SCALE // d1, ceil_div(c0 * SCALE, d0)),
        (s0 * SCALE // d0, ceil_div(s1 * SCALE, d1)),
    )


def sum_mod(a, b, cos):
    # |a e^{id} + b|^2 = (a-b)^2 + 2ab(1+cos d), for real a,b >= 0.
    difference = square((a[0] - b[1], a[1] - b[0]))
    cross = positive_product(positive_product(a, b), (SCALE + cos[0], SCALE + cos[1]))
    lo = (difference[0] + 2 * cross[0]) * SCALE
    hi = (difference[1] + 2 * cross[1]) * SCALE
    # Unitarity supplies the independent upper bound 1.
    return isqrt(lo), min(SCALE, 1 + isqrt(hi))


def moduli(indices, levels, sign, is_real):
    (c1, s1), (c2, s2), (c3, s3) = [half_angle(k, indices[k], levels[k]) for k in range(3)]
    cd = UNIT if is_real else half_angle(3, indices[3], levels[3])[0]
    if sign < 0:
        cd = -cd[1], -cd[0]
    neg = -cd[1], -cd[0]
    p = positive_product
    # Rows correspond to P01 V_CKM, and are in the same order as diag(1,zeta,zeta^2).
    return (
        (
            sum_mod(p(c3, s1), p(p(s3, s2), c1), cd),
            sum_mod(p(c3, c1), p(p(s3, s2), s1), neg),
            p(s3, c2),
        ),
        (p(c2, c1), p(c2, s1), s2),
        (
            sum_mod(p(s3, s1), p(p(c3, s2), c1), neg),
            sum_mod(p(s3, c1), p(p(c3, s2), s1), cd),
            p(c3, c2),
        ),
    )


def cone_nonempty(norms, inner=False):
    # Rows have nonnegative off-diagonal entries. If I/3 survives, so does q=(1,1,1).
    low, high = (1, 0) if inner else (0, 1)
    rows = [
        tuple(-norms[k][j][low] if i == k else norms[k][j][high] for k in range(3))
        for j in range(3)
        for i in range(3)
    ]
    if all(sum(row) >= 0 for row in rows):
        return True, True
    # An extreme ray of this pointed polyhedral cone is incident on >=2 independent facets.
    # The x,y,z>=0 constraints make it sufficient to test the nonnegative cross products.
    rows.extend(AXES)
    for (a, b, c), (d, e, f) in combinations(rows, 2):
        x, y, z = b * f - c * e, c * d - a * f, a * e - b * d
        if x <= 0 and y <= 0 and z <= 0:
            x, y, z = -x, -y, -z
        if min(x, y, z) < 0 or x + y + z == 0:
            continue
        if all(i * x + j * y + k * z >= 0 for i, j, k in rows[:-3]):
            return True, False
    return False, False


def classify(indices, levels, sign, is_real):
    mags = moduli(indices, levels, sign, is_real)
    live, identity = cone_nonempty(mags)
    if not live:
        return "all_states_empty", True
    # A feasible inner cone cannot certify a game. It shows that finer cells
    # cannot improve this particular triangle test when their outer grade agrees.
    inner_live, inner_identity = cone_nonempty(mags, inner=True)
    if identity:
        return "unresolved", inner_identity
    return "I3_empty_only", inner_live


def partition(is_real, max_depth, write_leaves=None):
    dim = 3 if is_real else 4
    counts, weight = Counter(), Counter()
    total = 2 << max_depth
    # Axis cycling uses relative half-angle widths. Each split bisects chart volume.
    for sign in (1, -1):
        stack = [(0, (0,) * dim, (0,) * dim)]
        while stack:
            depth, indices, levels = stack.pop()
            grade, terminal = classify(indices, levels, sign, is_real)
            if terminal or depth == max_depth:
                counts[grade] += 1
                weight[grade] += 1 << (max_depth - depth)
                if write_leaves is not None:
                    print(
                        json.dumps([sign, depth, indices, grade], separators=(",", ":")),
                        file=write_leaves,
                    )
                continue
            axis = depth % dim
            next_levels = list(levels)
            next_levels[axis] += 1
            children = list(indices)
            for bit in (1, 0):
                children[axis] = 2 * indices[axis] + bit
                stack.append((depth + 1, tuple(children), tuple(next_levels)))
    if sum(weight.values()) != total:
        raise ArithmeticError("partition volume mismatch")
    return {
        "dimension": dim,
        "depth": max_depth,
        "total_chart_volume": "25/216",
        "leaves": {g: counts[g] for g in GRADES},
        "chart_fractions": {g: str(Fraction(weight[g], total)) for g in GRADES},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--real-depth", type=int, default=18)
    parser.add_argument("--complex-depth", type=int, default=20)
    parser.add_argument(
        "--enumerate-leaves", type=Path, help="write a JSONL partition for each domain"
    )
    args = parser.parse_args()
    out = []
    for real, depth in ((True, args.real_depth), (False, args.complex_depth)):
        if depth < 0:
            parser.error("depths must be nonnegative")
        if args.enumerate_leaves is None:
            out.append(partition(real, depth))
        else:
            suffix = "real.jsonl" if real else "complex.jsonl"
            with args.enumerate_leaves.with_suffix("." + suffix).open("w") as f:
                out.append(partition(real, depth, f))
    if (args.real_depth, args.complex_depth) == (18, 20):
        archived = json.loads(Path(__file__).with_name("partition.json").read_text())
        if out != archived:
            raise ValueError("partition counts or exact chart volumes changed")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
