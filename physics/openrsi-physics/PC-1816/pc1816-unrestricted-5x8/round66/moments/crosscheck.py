"""Replay with ordered Gram products and explicit local permutation sums.

This cross-check shares the old factor definitions with the main checker.
It separately implements the new Gram entries, reindexing and expansion.
"""

import gzip
import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction as Q

import verify

if not __debug__:
    raise RuntimeError("Please enable assertions")

base = verify.base
vertices = set(range(4))
edges = list(itertools.combinations(range(4), 2))


def pairing(edge):
    return frozenset((frozenset(edge), frozenset(vertices.difference(edge))))


partitions = [pairing((0, j)) for j in (1, 2, 3)]


def translate(p):
    return (
        [edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges]
        + [6 + p[i] for i in range(4)]
        + [10 + partitions.index(pairing((p[0], p[j]))) for j in (1, 2, 3)]
    )


orders = list(itertools.permutations(range(4)))
maps = [[translate(p) for p in orders if b == 0 or p[3] == 3] for b in (0, 1)]


def symmetrize(branch, source):
    out = defaultdict(int)
    for perm in maps[branch]:
        for monomial, value in source.items():
            if value:
                out[tuple(sorted(perm[k] for k in monomial))] += value
    return out


def alternative_entry(label, i, j, vmax):
    atom = base.atom
    a, b, c, d, e, f = map(atom, (0, 1, 3, 5, 2, 4))
    x = 1 + a

    def power(n):
        return base.term([0] * n)

    def draw(k, t):
        if k < 5:
            return power(k)
        if k < 9:
            return power(k - 5) * ((b+c) if t == 2 else (e+f))
        if k < 12:
            return power(k - 9) * ((atom(9)-x) if t == 2 else (atom(8)-x))
        assert k == 12
        return 2*b*c if t == 2 else 2*e*f

    scale = 12 if label == 1 else 10**6
    if i == j == 12:
        cycle = 2*b*c*e*f
        if label == 1:
            # Use alternate representatives in the same global permutation orbits.
            extra = a*a*atom(6) - b*c - 2*a*b*f + 2*a*b*(atom(6)-1-d-f)
            return scale*cycle + (2*scale//3)*extra
        num = 2*vmax*scale
        assert num.denominator == 1
        return scale*cycle + num.numerator*a*a
    if 9 <= i < 12 and 9 <= j < 12:
        return scale*power(i+j-18)*x*(atom(10)-2*atom(8)+x)
    denom = 2**(int(5 <= i < 9) + int(5 <= j < 9))
    return (scale//denom)*draw(i, 2)*draw(j, 3)


def add_product(out, poly, shift, coeff):
    for m, t in poly.items():
        out[tuple(sorted(m + shift))] += coeff*t


def dot(left, right):
    assert len(left) == len(right)
    return sum(x*y for x, y in zip(left, right))


def run(name, homogeneous, vmax, target):
    file = verify.ROOT / (name + ".json.gz")
    with gzip.open(file) as stream:
        dat = json.load(stream)
    mu, scale, hi = dat['bound'], dat['scale'], dat['hi']
    assert dat['lo'] == 0 and Q(*hi) >= Q(3041, 10**6)
    total = 0
    global_sum = defaultdict(int)
    if homogeneous:
        global_sum[(0,)] = global_sum[(0, 0)] = -mu
    else:
        global_sum[()] = -mu
        global_sum[(0, 0)] = scale**2
    for kind, label, rows in dat['global']:
        total += len(rows[0][1])
        for i, col1 in rows:
            for j, col2 in rows:
                z = dot(col1, col2)
                if not z:
                    continue
                if kind == 'T5':
                    poly = alternative_entry(label, i, j, vmax)
                else:
                    poly = base.global_entry(kind, label, i, j, hi, 0)
                add_product(global_sum, poly, (), z)
    pooled = symmetrize(0, global_sum)
    local = [defaultdict(int), defaultdict(int)]
    for b, m, t in dat['eq']:
        add_product(local[b], base.DET_H, tuple(map(int, m)), -t)
    for b, kind, order, rows in dat['forms']:
        mat = base.factor(b, kind, order)
        total += len(rows[0][2])
        parsed = [(j, tuple(map(int, m)), c) for j, m, c in rows]
        for i, u, left in parsed:
            for j, v, right in parsed:
                z = dot(left, right)
                if z:
                    add_product(local[b], mat[i][j], u+v, z)

    norms = []
    weights = [2]*6 + [9]*4 + [27]*3
    for b in (0, 1):
        data = symmetrize(b, local[b])
        n = len(maps[b])
        for m, t in pooled.items():
            data[m] += n*t
        if homogeneous and b == 0:
            assert all(sum(j >= 6 for j in m) <= 1 for m, t in data.items() if t)
            assert sum(t for m, t in data.items() if all(j >= 6 for j in m)) == 0
        w = sum(abs(t)*math.prod(weights[j] for j in m) for m, t in data.items())
        norms.append(Q(w, n))
    error = 128*norms[0] + 96*norms[1] if homogeneous else max(norms)
    value = (mu + error/24) / (scale**2)
    assert value < target
    squares, center, residual = verify.compare(file, homogeneous, Q(3041, 10**6), vmax)
    assert squares == total and center + residual == value
    print(f"PASS {name}, ordered expansion agrees exactly for {total} squares", flush=True)


if __name__ == "__main__":
    run('direct', True, None, -Q(66, 10**9))
    run('bound', False, Q(209388, 10**6), Q(1645, 10**6))
    run('rigidity', True, Q(75, 1000), -Q(47, 10**6))
