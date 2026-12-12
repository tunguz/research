#!/usr/bin/env python3
"""Independent re-check of claim C6 (track C2):

  Projective Bob only (continuously oriented bases), E57 six-basis Alice,
  maximally entangled state: min #Bob bases = 9, reached by 5 orbits
  (realizable); all 326 other orbits need >= 11 even counting unrealizable
  free bases; after the best 6 projective bases >= 10 words always survive.

Independent code: exact arithmetic in Z[w] (w = exp(2 pi i/3)); own case
split for candidate Bob bases; own symmetry group / orbit check; lower bounds
by exact rational LP-dual certificates (LP solved with Clarabel via cvxpy, not
HiGHS); integer gaps closed with CaDiCaL SAT (pysat), not MILP.

Only inputs read from the track: the orbit representative list
(results/e57_six_reps.json) and the claimed per-orbit records
(results/e57_six.jsonl) for comparison.
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'survivors', 'results'))

# ---------------------------------------------------------------- Z[w] arithmetic
# element (a, b) = a + b w,  w^2 = -1 - w
Z0 = (0, 0)


def emul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def eadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def esub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def econj(x):
    a, b = x
    return (a - b, -b)


def enorm(x):
    a, b = x
    return a * a - a * b + b * b


def inner(u, v):          # <u, v> = sum conj(u_i) v_i
    s = Z0
    for p, q in zip(u, v):
        s = eadd(s, emul(econj(p), q))
    return s


def cross(u, v):
    return (esub(emul(u[1], v[2]), emul(u[2], v[1])),
            esub(emul(u[2], v[0]), emul(u[0], v[2])),
            esub(emul(u[0], v[1]), emul(u[1], v[0])))


def perp(u, v):           # vector orthogonal (Hermitian) to u and v; None if parallel
    c = cross(u, v)
    if all(z == Z0 for z in c):
        return None
    return tuple(econj(z) for z in c)


def orth(u, v):
    return inner(u, v) == Z0


def rkey(v):
    """Exact canonical key of the ray C v: v / v_k (k first nonzero), in Q(w)."""
    k = next(i for i in range(3) if v[i] != Z0)
    y = v[k]
    n = enorm(y)
    cy = econj(y)
    out = []
    for z in v:
        p = emul(z, cy)
        out.append((Fraction(p[0], n), Fraction(p[1], n)))
    return tuple(out)


# ---------------------------------------------------------------- E57 library
ZETA = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]   # zeta^k, zeta = exp(i pi/3) = 1 + w
VALS = [Z0] + ZETA


def build_library():
    rays, keys = [], set()
    for v in itertools.product(VALS, repeat=3):
        if all(z == Z0 for z in v):
            continue
        k = rkey(v)
        if k in keys:
            continue
        keys.add(k)
        rays.append(v)
    n = len(rays)
    O = [[orth(rays[i], rays[j]) for j in range(n)] for i in range(n)]
    bases = [(i, j, k) for i in range(n) for j in range(i + 1, n) if O[i][j]
             for k in range(j + 1, n) if O[i][k] and O[j][k]]
    return rays, bases


def group_base_perms(rays, bases):
    idx = {rkey(v): i for i, v in enumerate(rays)}
    bidx = {tuple(sorted(b)): j for j, b in enumerate(bases)}
    perms, seen = [], set()
    for P in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                for cj in (False, True):
                    D = ((1, 0), ZETA[a], ZETA[b])
                    rp = []
                    for v in rays:
                        w = tuple(econj(z) for z in v) if cj else v
                        w = tuple(emul(D[i], w[P[i]]) for i in range(3))
                        rp.append(idx[rkey(w)])        # KeyError would mean not a symmetry
                    bp = tuple(bidx[tuple(sorted(rp[i] for i in B))] for B in bases)
                    if bp not in seen:
                        seen.add(bp)
                        perms.append(bp)
    return perms


# ---------------------------------------------------------------- Bob masks
def config_masks(rays, bases, conf):
    """Exact exclusion masks (Python-int bitsets over the 3^m Alice words) of
    candidate projective Bob bases, by my own case split on how many outcomes
    of the Bob basis are special lines (rays orthogonal to >= 2 non-parallel
    Alice rays):
      A  >= 2 special lines s _|_ t, third = perp(s,t)           (realizable)
      B  exactly 1 special line r, b2 = perp(r,a), b3 = perp(r,b2) (realizable)
      B' r an Alice direction, b2, b3 generic in r-perp: H(r) & C(r) (realizable)
      F  no special line: three distinct Alice directions, C(a1)&C(a2)&C(a3)
         (conservative: all triples kept, realizable or not).
    Returns (realizable_masks:set, free_masks:set, nwords)."""
    m = len(conf)
    alice = [[rays[i] for i in bases[b]] for b in conf]
    words = list(itertools.product(range(3), repeat=m))
    nw = len(words)
    fix = [[0, 0, 0] for _ in range(m)]
    for wi, w in enumerate(words):
        for x in range(m):
            fix[x][w[x]] |= (1 << wi)
    # distinct Alice directions with their slot masks C(d)
    dkeys, dvec, dcont = [], [], []
    for x in range(m):
        for o in range(3):
            v = alice[x][o]
            k = rkey(v)
            if k in dkeys:
                dcont[dkeys.index(k)] |= fix[x][o]
            else:
                dkeys.append(k); dvec.append(v); dcont.append(fix[x][o])
    nd = len(dvec)

    def H(v):
        h = 0
        for d in range(nd):
            if orth(dvec[d], v):
                h |= dcont[d]
        return h

    # special lines
    L, Lkeys = [], set()
    for i in range(nd):
        for j in range(i + 1, nd):
            p = perp(dvec[i], dvec[j])
            k = rkey(p)
            if k not in Lkeys:
                Lkeys.add(k); L.append(p)
    HL = [H(s) for s in L]
    real, free = set(), set()
    nL = len(L)
    # A
    for i in range(nL):
        for j in range(i + 1, nL):
            if orth(L[i], L[j]):
                mk = HL[i] & HL[j]
                if mk:
                    mk &= H(perp(L[i], L[j]))
                    if mk:
                        real.add(mk)
    # B
    for i in range(nL):
        r = L[i]
        if not HL[i]:
            continue
        for d in range(nd):
            v2 = perp(r, dvec[d])
            if v2 is None:
                continue
            mk = HL[i] & H(v2)
            if mk:
                v3 = perp(r, v2)
                mk &= H(v3)
                if mk:
                    real.add(mk)
    # B'
    for d in range(nd):
        mk = H(dvec[d]) & dcont[d]
        if mk:
            real.add(mk)
    # F (conservative)
    for i, j, k in itertools.combinations(range(nd), 3):
        mk = dcont[i] & dcont[j] & dcont[k]
        if mk:
            free.add(mk)
    stats = {'ndir': nd, 'nspecial': nL}
    return real, free, nw, stats


def maximal(masks):
    ms = sorted(set(x for x in masks if x), key=lambda x: x.bit_count(), reverse=True)
    out = []
    for x in ms:
        if not any((x | o) == o for o in out):
            out.append(x)
    return out


def bitlist(x):
    out = []
    while x:
        low = x & -x
        out.append(low.bit_length() - 1)
        x ^= low
    return out
