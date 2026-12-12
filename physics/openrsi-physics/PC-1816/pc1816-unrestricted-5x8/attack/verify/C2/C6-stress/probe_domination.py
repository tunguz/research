#!/usr/bin/env python3
"""Numerical probe of mask-family completeness (does not use the case analysis):
generate many structured / random orthonormal Bob bases, compute their actual
exclusion sets (|<a,b>| < 1e-9), and check that each is contained in one of the
conservative candidate masks (c6lib, exact).  A violation would expose a Bob
basis the candidate enumeration misses."""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import eis  # noqa
import c6lib as L  # noqa

rng = np.random.default_rng(12345)
R, B = eis.e57_library()
TOL = 1e-9


def nrm(v):
    n = np.linalg.norm(v)
    return None if n < 1e-10 else v / n


def cperp(a, b):
    return nrm(np.conj(np.cross(a, b)))


def rand_in_perp(a):
    v = rng.normal(size=3) + 1j * rng.normal(size=3)
    v = v - np.vdot(a, v) * a
    return nrm(v)


def run(idx, nrand=4000):
    mm, masks, S, dirs, slots = L.config_masks(R, B, idx, return_kinds=True)
    m = len(idx)
    W, FIX = L.word_fix(m)
    A = np.array([eis.to_complex(s) for s in slots]); A = A / np.linalg.norm(A, axis=1)[:, None]
    Sc = np.array([eis.to_complex(s) for s in S]); Sc = Sc / np.linalg.norm(Sc, axis=1)[:, None]

    def mask_of(bb):
        rows = []
        for b in bb:
            z = np.abs(A.conj() @ b) < TOL
            rows.append((z.astype(np.int32) @ FIX.astype(np.int32)) > 0)
        return L.to_int(rows[0] & rows[1] & rows[2])

    def dominated(q):
        return q == 0 or any((q | M) == M for M in mm)

    gen = []
    # F1: special line s, b2 orthogonal to s and to another special line t
    for i in range(len(Sc)):
        for j in range(len(Sc)):
            if i == j:
                continue
            b2 = cperp(Sc[i], Sc[j])
            if b2 is None:
                continue
            gen.append(('F1', [Sc[i], b2, cperp(Sc[i], b2)]))
    # F2: special line s, b2 orthogonal to s and an Alice ray, plus random rotations in s^perp
    for i in range(len(Sc)):
        for a in A:
            b2 = cperp(Sc[i], a)
            if b2 is not None:
                gen.append(('F2', [Sc[i], b2, cperp(Sc[i], b2)]))
        for _ in range(5):
            b2 = rand_in_perp(Sc[i])
            gen.append(('F2r', [Sc[i], b2, cperp(Sc[i], b2)]))
    # F3: b1 random in a^perp, b2 = perp(b1, a'), b3 = perp(b1, b2)
    for _ in range(nrand):
        a, a2 = A[rng.integers(len(A))], A[rng.integers(len(A))]
        b1 = rand_in_perp(a)
        b2 = cperp(b1, a2)
        if b2 is None:
            continue
        gen.append(('F3', [b1, b2, cperp(b1, b2)]))
    # F4: b1 = Alice ray, b2 random in its perp
    for a in A:
        for _ in range(5):
            b2 = rand_in_perp(a)
            gen.append(('F4', [a, b2, cperp(a, b2)]))
    # F5: all 22 E57 library bases
    Rc = np.array([eis.to_complex(r) for r in R]); Rc = Rc / np.linalg.norm(Rc, axis=1)[:, None]
    for bb in B:
        gen.append(('F5', [Rc[i] for i in bb]))
    # F6: orthonormal triples inside special lines + Alice rays (closure-style library)
    P = list(Sc) + list(A)
    Pn = np.array(P)
    O = np.abs(Pn.conj() @ Pn.T) < TOL
    for i in range(len(P)):
        for j in range(i + 1, len(P)):
            if O[i, j]:
                gen.append(('F6', [P[i], P[j], cperp(P[i], P[j])]))
    viol = {}
    nonzero = {}
    for fam, bb in gen:
        if any(b is None for b in bb):
            continue
        q = mask_of(bb)
        if q:
            nonzero[fam] = nonzero.get(fam, 0) + 1
        if not dominated(q):
            viol[fam] = viol.get(fam, 0) + 1
    return {'idx': list(idx), 'generated': len(gen), 'nonzero_masks_by_family': nonzero, 'violations': viol}


if __name__ == '__main__':
    out = []
    for idx in [(1, 2, 3, 4, 5, 6), (0, 1, 10, 13, 18, 21), (0, 10, 11, 12, 16, 19), (1, 4, 11, 14, 16, 19),
                (0, 1, 2, 4, 5, 7), (1, 10, 11, 13, 16, 20), (0, 10, 13, 18, 21)]:
        r = run(idx)
        print(r, flush=True)
        out.append(r)
    json.dump(out, open(os.path.join(HERE, 'results', 'probe_domination.json'), 'w'), indent=1)
