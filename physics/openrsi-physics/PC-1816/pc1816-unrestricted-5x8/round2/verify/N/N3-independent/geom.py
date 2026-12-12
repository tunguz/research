#!/usr/bin/env python3
"""Independent exact geometry for the E57 configuration (verifier N3).

Numbers in Q(sqrt(-3)) are pairs (p, q) of Fractions meaning p + q*i*sqrt(3).
E57 rays: vectors with entries in {0} u {6th roots of unity}, deduplicated up
to a phase, in the order of itertools.product over
vals = [0, w^0, w^1, ..., w^5]  (w = exp(i pi/3)), first representative kept.
Bases: mutually orthogonal ray triples (i<j<k), lexicographic.
Written from the description of search/library_sweep.py (order convention
only); no code imported from the track.
"""
import itertools
from fractions import Fraction as Fr

import numpy as np

H = Fr(1, 2)
# w^k = cos + i sin; sin(k pi/3) = q*sqrt(3) with q in {0, +-1/2}
ROOT6 = [(Fr(1), Fr(0)), (H, H), (-H, H), (Fr(-1), Fr(0)), (-H, -H), (H, -H)]
ZERO = (Fr(0), Fr(0))


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def mul(a, b):
    return (a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def conj(a):
    return (a[0], -a[1])


def iszero(a):
    return a[0] == 0 and a[1] == 0


def tocomplex(a):
    return complex(float(a[0]), float(a[1]) * 3 ** 0.5)


def herm(a, v):
    """<a, v> = sum conj(a_i) v_i"""
    s = ZERO
    for x, y in zip(a, v):
        s = add(s, mul(conj(x), y))
    return s


def cross(a, b):
    return (sub(mul(a[1], b[2]), mul(a[2], b[1])),
            sub(mul(a[2], b[0]), mul(a[0], b[2])),
            sub(mul(a[0], b[1]), mul(a[1], b[0])))


def vconj(a):
    return tuple(conj(x) for x in a)


def is_zero_vec(a):
    return all(iszero(x) for x in a)


def same_line(a, b):
    """a, b proportional over C (nonzero vectors)"""
    return is_zero_vec(cross(a, b))


def perp(a, b):
    """common Hermitian perpendicular of a and b: conj(a x b)"""
    return vconj(cross(a, b))


def e57_rays():
    vals = [None] + list(range(6))
    rays = []
    for t in itertools.product(vals, repeat=3):
        if all(e is None for e in t):
            continue
        v = tuple(ZERO if e is None else ROOT6[e] for e in t)
        if not any(same_line(v, r) for r in rays):
            rays.append(v)
    return rays


def bases_of(rays):
    n = len(rays)
    orth = [[iszero(herm(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    out.append((i, j, k))
    return out


def normf(v):
    c = np.array([tocomplex(x) for x in v])
    return c / np.linalg.norm(c)


class Config:
    def __init__(self, idx):
        self.rays_lib = e57_rays()
        self.bases = bases_of(self.rays_lib)
        self.idx = idx
        self.alice = [[self.rays_lib[i] for i in self.bases[b]] for b in idx]
        self.m = len(idx)
        self.rays = [v for B in self.alice for v in B]
        self.slot = [(x, o) for x in range(self.m) for o in range(3)]
        self.words = list(itertools.product(range(3), repeat=self.m))
        self.nw = len(self.words)
        # all lines that are orthogonal to >= 2 non-parallel Alice rays
        cands = []
        for i, j in itertools.combinations(range(len(self.rays)), 2):
            a, b = self.rays[i], self.rays[j]
            if same_line(a, b):
                continue
            v = perp(a, b)
            if not any(same_line(v, c) for c in cands):
                cands.append(v)
        self.lines = cands
        # incidences: S[x] = set of outcomes o with ray (x,o) orthogonal to v
        self.inc = []
        for v in self.lines:
            S = [set() for _ in range(self.m)]
            for s, a in enumerate(self.rays):
                if iszero(herm(a, v)):
                    x, o = self.slot[s]
                    S[x].add(o)
            self.inc.append(S)
        self.linef = [normf(v) for v in self.lines]
        self.rayf = [normf(a) for a in self.rays]
        # distinct rays (up to phase) for the plane blocks
        self.distinct = []   # list of (ray, [slots])
        for s, a in enumerate(self.rays):
            for d in self.distinct:
                if same_line(d[0], a):
                    d[1].append(self.slot[s])
                    break
            else:
                self.distinct.append((a, [self.slot[s]]))

    def hit_line(self, g):
        S = self.inc[g]
        return [wi for wi, w in enumerate(self.words) if any(w[x] in S[x] for x in range(self.m))]

    def hit_plane(self, d):
        slots = self.distinct[d][1]
        return [wi for wi, w in enumerate(self.words) if any(w[x] == o for (x, o) in slots)]
