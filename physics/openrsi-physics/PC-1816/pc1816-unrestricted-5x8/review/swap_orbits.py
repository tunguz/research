#!/usr/bin/env python3
"""Symmetry classes of the extra bases.  Group: coordinate permutations, diagonal phases diag(1, z, z') with z, z'
sixth roots of unity, and complex conjugation; all 432 elements preserve Cabello's nine bases.  Prints the orbits
on the other 13 E57 bases and on pairs of them.   Exact up to the 1e-6 rounding used to match rays."""
import common
import itertools

import numpy as np
import core

rays, bases = core.library('e57')
R = [np.array(r, dtype=complex) for r in rays]


def key(v):
    v = np.array(v, dtype=complex)
    v = v / [z for z in v if abs(z) > 1e-9][0]
    v = v / np.linalg.norm(v)
    return tuple(np.round(v, 6).real.tolist() + np.round(v, 6).imag.tolist())


rk = {key(r): i for i, r in enumerate(R)}
bk = {frozenset(b): i for i, b in enumerate(bases)}
z6 = [np.exp(2j * np.pi * k / 6) for k in range(6)]
group = []
for perm in itertools.permutations(range(3)):
    P = np.zeros((3, 3))
    for i, j in enumerate(perm):
        P[j, i] = 1
    for a in z6:
        for b in z6:
            for conj in (False, True):
                group.append((P @ np.diag([1, a, b]), conj))


def act(g, bi):
    M, conj = g
    return bk[frozenset(rk[key(M @ (R[ri].conj() if conj else R[ri]))] for ri in bases[bi])]


nine = set(common.NINE)
G = [g for g in group if {act(g, b) for b in nine} == nine]
print('group elements preserving the nine bases: %d of %d' % (len(G), len(group)))


def orbits(items, f):
    seen, out = set(), []
    for it in items:
        if it in seen:
            continue
        orb = {f(g, it) for g in G}
        seen |= orb
        out.append(orb)
    return out


others = [common.STD] + common.FOURIER
print('orbit sizes on the 13 other bases:', [len(o) for o in orbits(others, act)])
for o in orbits([frozenset(p) for p in itertools.combinations(others, 2)], lambda g, p: frozenset(act(g, b) for b in p)):
    reps = sorted(tuple(sorted(p)) for p in o if 10 in p and (0 in p or min(p) == 10))
    print('pair class of size %2d; members {0,10} or {10,b}: %s' % (len(o), reps))
