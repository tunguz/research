#!/usr/bin/env python3
"""Independent exact replay of the repeated-ray word bound. Python >= 3.9."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def extra_triples(n):
    """Upper bounds on residual triple masks given distinct genuine pairs."""
    # Three spanning Bob directions, one or two targets per direction.
    # A singleton is padded with its own dummy. No common endpoint.
    f = [-1]*4
    for edges in combinations(combinations(range(6), 2), 3):
        if set.intersection(*map(set, edges)):
            continue
        hits = {frozenset(choice) for choice in product(*edges)}
        counts = Counter(len(c) for c in hits if not any(h < c for h in hits))
        r, t = counts[2], counts[3]
        require(r <= 3 and sum(counts.values()) == r+t, "unexpected cover")
        # If a pair does not kill the full input, at most two triples
        # replace it using one omitted slot not hit by either label.
        for g in range(r+1):
            f[g] = max(f[g], t+2*(r-g))
    require(f == [8, 4, 2, 0], "one-input triple counts")
    table = [0]
    for _ in range(n):
        table = [max(table[p-g]+f[g] for g in range(4) if 0 <= p-g < len(table))
                 for p in range(len(table)+3)]
    require(table == sorted(table, reverse=True), "duplicate-pair adjustment")
    return table


def partitions(m, ceiling=None):
    """Support sizes of repeated labels, disjoint, in descending order."""
    yield ()
    for k in range(2, min(m, ceiling or m)+1):
        for tail in partitions(m-k, k):
            yield (k,) + tail


def attempt(m, groups, extra):
    # At 5x8 a size-three block gets a different sampling probability.
    special = m == 5 and groups[:1] == (3,)
    unit = [F(3, 64) if special and i == 0 else F(1, 20)
            for i in range(len(groups))]
    labels = 5*m - sum(groups) + len(groups)
    maximum = F(0)
    for p in range(min(labels+1, len(extra))):
        for h in product(*(range(min(p, 4*k)+1) for k in groups)):
            low = p-sum(h)
            if low < 0:
                continue
            inside = [a*r for a, r in zip(h, unit)]
            base = F(low, 25) + F(extra[p], 80)
            if special:
                base += F(min(2, low), 100)
            cost = base + 1 - prod(1-v for v in inside)
            for i, k in enumerate(groups):
                outside = max(0, p-(8*k+2)+h[i])
                cost = min(cost, base+sum(inside)-inside[i]*F(outside, 25))
            maximum = max(maximum, cost)
    return maximum


def one_block(L, extra, c, x=0, y=0, w=F(1)):
    """L untouched fives. c common labels, x and y privates, weight w.
    x=y=0 also models a single shorter row or complete inclusion.
    """
    A = (1-w)/(x*y) if x and y else 0
    B = (1-w)/(5*x) if x else 0
    C = (1-w)/(5*y) if y else 0
    D = w/(5*c)
    T = max(F(1, 25), A, B, C, D)/5
    maximum = F(0)
    for h in range(min(2*x, 2*y, x*y)+1):
        for b in range(2*x-2*h+1):
            for g in range(2*y-2*h+1):
                for d in range(2*c+1):
                    for z in range((10*L-b-g-d)//2+1):
                        p = h+b+g+d+z
                        if p >= len(extra):
                            continue
                        cost = A*h+B*b+C*g+D*d+F(z, 25)+T*extra[p]
                        cost -= A*h*F(z, 25)
                        cost -= D*max(0, d*(z-10)+F(d*d, L))/50
                        maximum = max(maximum, cost)
    return maximum


def verify():
    for m, n, count in ((5, 8, 7), (6, 7, 11)):
        rows = list(partitions(m))
        require(len(rows) == len(set(rows)) == count, "incorrect pattern count")
        extra = extra_triples(n)
        for group in rows:
            if group and group[0] >= m-1:
                print(f"PASS {m}x{n} {group} direct spanning argument")
                continue
            maximum = attempt(m, group, extra)
            require(maximum < 1, f"{m}x{n} {group} inconclusive at {maximum}")
            print(f"PASS {m}x{n} {group} exclusion probability <= {maximum}")

        for c, percent in enumerate((30, 63, 89), 1):
            answer = one_block(m-2, extra, c, 4-c, 5-c, F(percent, 100))
            require(answer < 1, f"overlap {c} inconclusive")
            print(f"PASS {m}x{n} one 4 and other 5s, overlap {c}, bound {answer}")
        for k in ((4,) if m == 5 else (3, 4)):
            for L in (m-1, m-2):
                answer = one_block(L, extra, k)
                require(answer < 1, f"single block {k} inconclusive")
                print(f"PASS {m}x{n} one {k} and {L} private 5s, bound {answer}")


if __name__ == "__main__":
    verify()

