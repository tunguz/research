"""Audit the weighted product table and the inverse and square-root recurrences."""

from itertools import product
from collections import Counter
from fractions import Fraction as Q
import re

import sympy as sy
import scale_flow as s


def check(n=5, w=2):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    src = s.source(n, w)
    indexes = s.indices(n, w)

    def wt(q):
        return q[0] + q[1] + w * q[2]

    assert set(indexes) == {
        q for q in product(range(n + 1), repeat=3) if 1 <= wt(q) <= n
    }
    hbits = {int(k): v for k, v in re.findall(r"u\.h\[(\d+)\]=([^;]+);", src)}
    deg = list(
        map(
            int,
            re.search(r"constexpr int degree\[\]=\{([^\}]+)\}", src)
            .group(1)
            .split(","),
        )
    )
    for i, idx in enumerate(indexes):
        assert deg[i] == wt(idx)
        if i < 3:
            continue
        pol = Counter(map(int, re.findall(r"u\.h\[(\d+)\]", hbits[i])))
        assert tuple(pol[i] for i in range(3)) == idx
    pairs = Counter()
    sizes = []
    for j, vals in re.findall(r"a\[(\d+)\] \+= ([^;]+);", src):
        pp = re.findall(r"p\.a\[(\d+)\]\*q\.a\[(\d+)\]", vals)
        assert len(pp) == len(vals.split("+"))
        for x, y in pp:
            pairs[int(x), int(y), int(j)] += 1
        sizes.append(len(pp))
    weighted = []
    for i, idx in enumerate(indexes):
        for j, jdx in enumerate(indexes):
            k = tuple(sum(v) for v in zip(idx, jdx))
            if wt(k) > n:
                assert deg[j] >= n + 1 - deg[i]
                weighted.append((i, j))
            else:
                assert pairs[i, j, indexes.index(k)] == 1
                del pairs[i, j, indexes.index(k)]
    assert not pairs
    assert sum(sizes) + len(weighted) == len(indexes) ** 2
    assert max(sizes) + 2 * 34 + 10 < 200
    assert Q(200, 2**53 - 200) < Q(1, 2**41)
    # Independent power series coefficients by symbolic differentiation.

    t = sy.Symbol("x", positive=True)
    for k in (-1, sy.Rational(1, 2)):
        q = t**k
        for i in range(1, n + 2):
            q = sy.simplify(q * (k + 1 - i) / i / t)
            assert sy.simplify(sy.diff(t**k, t, i) / sy.factorial(i) - q) == 0
    print(
        "PASS",
        n,
        w,
        len(indexes),
        "retained",
        sum(sizes),
        "dropped",
        len(weighted),
        "max per component",
        max(sizes),
    )


if __name__ == "__main__":
    check()
