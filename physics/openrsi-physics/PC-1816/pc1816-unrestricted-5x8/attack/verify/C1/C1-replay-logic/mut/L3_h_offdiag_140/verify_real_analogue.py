#!/usr/bin/env python3
"""Exact certificate for the real analogue of Cabello's five settings.

The settings are the axes and the four signed copies of the columns of
[[1,2,2],[2,1,-2],[2,-2,1]] / 3.  For ANY shared two-qutrit state and
finite Bob POVMs, a perfect strategy without perfect classical responses
using these Alice settings requires at least eleven Bob settings.

Use the real part of the transposed unnormalized conditional states F on
Alice. This preserves PSD, their common trace-one sum G, and all joint
probabilities because the Alice projectors are real. Refine each real F
into positive rank-one terms. Each word excluded before refinement stays
excluded. A word can be excluded only if G is a sum of operators supported
on the five perpendicular planes of its rays.

The singleton matrix and its signed permutations are PSD on such a word's
five planes, so their pairings with G are nonnegative in any viable game.
Thus 240 |G_ij| <= 225 d_k - 224 d_i for distinct i,j,k, with d_i=G_ii.
The diagonal range is <= min(d_i)/224 <= 1/672, and |d_i-1/3| <= 1/1008.
Also 240 |G_ij| <= d_k + 224(d_k-d_i) <= 2/3+1/1008 < 240/350.

For fixed-Alice projections, any direction annihilating at least two
distinct Alice rays must lie on a pair perpendicular. A direction hitting
only a single ray belongs to its entire perpendicular plane. For a set of
words to be excluded by one setting, each component of G must lie in an
eligible line or plane. A certificate K nonnegative on these subspaces
has tr(KG)>=0. Each supplied K instead has tr(KG)<0 throughout the
diagonal/off-diagonal bounds just derived. All calculations use integers.

The word-first enumeration retains the maximum word weight leading to
each eligible type set. A separated type set and all its subsets can be
discarded. This allows all numbers of effects. The total word weight is
42 and the largest potentially attainable weight per input is four.
"""

from functools import reduce
from itertools import combinations, permutations, product
import json
from math import gcd


AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
BASE = ((1, 2, 2), (2, 1, -2), (2, -2, 1))
PAIRS = ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))
SEEDS = (
    (-2, 0, 1, -2, -2, 0), (-4, -1, 4, -2, 0, 0),
    (-2, 0, 1, -2, 0, 0), (-2, 0, 1, 0, 0, -1),
    (-1, 0, 0, -2, -1, -1), (-12, 0, 5, 0, -2, 0),
    (1, 501, -999, 500, 1000, -500), (1, -856, -70, -1000, 1000, 333),
    (1000, -998, -998, -749, 750, 1000), (150, -1000, 92, 223, -117, -266),
    (418, -1000, 1, -167, 417, 500), (450, -1000, 1, -199, 0, 154),
    (6671, -10000, -7488, 3927, -4706, 10000),
)
SYMMETRIES = tuple((p, (1, s, t)) for p in permutations(range(3))
                   for s, t in product((-1, 1), repeat=2))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def ray(v):
    div = reduce(gcd, v, 0)
    if next(x for x in v if x) < 0:
        div = -div
    return tuple(x//div for x in v)


def cross(a, b):
    return ray((a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]))


def plane(a):
    e = min(AXES, key=lambda v: abs(dot(a, v)))
    u = cross(a, e)
    return u, cross(a, u)


def bilinear(a, b, k):
    return sum(a[i]*b[j]*v if i == j else (a[i]*b[j]+a[j]*b[i])*v
               for (i, j), v in zip(PAIRS, k))


def positive_on(basis, k):
    u = basis[0]
    a = bilinear(u, u, k)
    if len(basis) == 1:
        return a >= 0
    v = basis[1]
    b = bilinear(v, v, k)
    c = bilinear(u, v, k)
    return a >= 0 and b >= 0 and a*b >= c*c


def transform(v, p, signs):
    return ray(tuple(s*v[j] for s, j in zip(signs, p)))


def matrices(seeds):
    expanded = set()
    for x, y, z, a, b, c in seeds:
        mat = ((x, a, b), (a, y, c), (b, c, z))
        for p, signs in SYMMETRIES:
            expanded.add(tuple(signs[i]*signs[j]*mat[p[i]][p[j]] for i, j in PAIRS))
    return expanded


def verify(seeds=SEEDS):
    bases = [AXES] + [tuple(transform(v, (0, 1, 2), (1, s, t)) for v in BASE)
                      for s, t in product((-1, 1), repeat=2)]
    rays = [v for basis in bases for v in basis]
    assert len(set(rays)) == 15 and all(not dot(a,b) for basis in bases for a,b in combinations(basis, 2))
    basis_index = {frozenset(b): i for i, b in enumerate(bases)}
    weighted = {}
    for indices, weight in [((0,0,0,0,0), 2), ((0,0,1,2,1), 1), ((0,1,1,2,2), 1)]:
        word = [basis[j] for basis, j in zip(bases, indices)]
        for p, signs in SYMMETRIES:
            mapped = [None]*5
            for basis, a in zip(bases, word):
                image = frozenset(transform(v, p, signs) for v in basis)
                mapped[basis_index[image]] = transform(a, p, signs)
            assert None not in mapped
            old = weighted.setdefault(tuple(mapped), weight)
            assert old == weight
    assert len(weighted) == 39 and sum(weighted.values()) == 42

    special = ((1,0,0), (2,-1,2), (2,-1,-2), (2,-2,-1), (2,-2,1))
    h = (-224, 0, 225, 140, 0, 0)
    assert all(a in b and positive_on(plane(a), h) for a, b in zip(special, bases))
    lines = sorted({cross(a,b) for a,b in combinations(rays, 2)})
    spaces = [(v,) for v in lines] + [plane(v) for v in rays]
    assert len(lines) == 69
    forms = matrices(seeds)
    masks = []
    for k in forms:
        # 25200 times a uniform upper bound on tr(KG) for viable G.
        assert 8400*sum(k[:3])+25*sum(map(abs,k[:3]))+144*sum(map(abs,k[3:])) < 0
        masks.append(sum(1<<j for j, basis in enumerate(spaces) if positive_on(basis, k)))
    masks = set(masks)
    states = {(1<<len(spaces))-1: 0}
    for word, weight in sorted(weighted.items()):
        t = sum(1<<j for j, line in enumerate(lines) if any(dot(line,a)==0 for a in word))
        t |= sum(1<<j for j, a in enumerate(rays, len(lines)) if a in word)
        additions = {}
        for support, value in states.items():
            reduced = support & t
            candidate = value + weight
            if candidate > max(states.get(reduced,-1), additions.get(reduced,-1)):
                additions[reduced] = candidate
        for support, value in additions.items():
            if not any((support & m) == support for m in masks):
                states[support] = value
    cap = max(states.values())
    assert cap <= 4, f"Unseparated eligible set permits weight {cap}"
    return dict(weight=sum(weighted.values()), weighted_words=len(weighted), line_types=len(lines),
                plane_types=len(rays), seed_matrices=len(seeds), expanded_matrices=len(forms),
                max_unseparated_weight=cap, minimum_Bob_settings_lower_bound=(42+cap-1)//cap)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled.')
    print(json.dumps(verify(), indent=2))
