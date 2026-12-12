#!/usr/bin/env python3
"""Independent recomputation of the 'conservative projective' fractional
cover (Bob restricted to orthonormal bases, every free triple of Alice rays
counted whether or not an orthonormal Bob basis realizing it exists).

Derived from first principles (not the track's code): a Bob orthonormal
basis {b1,b2,b3} excluding a nonempty word set has every b_j orthogonal to at
least one Alice ray.  A vector orthogonal to two distinct rays is a special
line.  Cases:
  (A) two orthogonal special lines s,t  -> basis (s, t, s x t)
  (B) one special line s and an Alice ray a (not parallel to s) with b2 _|_ a
      -> basis (s, perp(s,a), perp(s, perp(s,a)))
  (C) b1 parallel to an Alice ray r, b2,b3 free in r^perp (both kill r)
  (D) no special line: b_j kills only a_j, three distinct rays (conservative:
      all triples kept, realizable or not).
Also computes the 'realizable-free-only' variant using an independent
numerical existence test for free triples (grid + least squares on the
torus of orthonormal bases), for information.
"""
import itertools
import json
import sys

import numpy as np

from indep_cover import library, bases, Model, maximal, lp, TOL, normalize


def perp(a, b):
    c = np.conj(np.cross(a, b))
    n = np.linalg.norm(c)
    return None if n < 1e-12 else c / n


def masks_conservative(M, alice):
    slots = [(x, i) for x in range(M.m) for i in range(3)]
    vec = {s: normalize(alice[s[0]][s[1]]) for s in slots}
    W = M.W

    def wm_of_vec(v):
        k = np.zeros(M.nw, dtype=bool)
        for (x, i) in slots:
            if abs(np.vdot(vec[(x, i)], v)) < TOL:
                k |= (W[:, x] == i)
        return k

    def contains(r):
        k = np.zeros(M.nw, dtype=bool)
        for (x, i) in slots:
            if abs(abs(np.vdot(vec[(x, i)], r)) - 1) < TOL:
                k |= (W[:, x] == i)
        return k

    out = {}

    def add(k, fam):
        if k.any():
            m = M._tomask(k)
            out.setdefault(m, fam)

    L = M.lines
    wmL = [wm_of_vec(s) for s in L]
    for i, j in itertools.combinations(range(len(L)), 2):
        if abs(np.vdot(L[i], L[j])) < TOL:
            add(wmL[i] & wmL[j] & wm_of_vec(perp(L[i], L[j])), 'A')
    for i, s in enumerate(L):
        for a in M.reps:
            if abs(abs(np.vdot(a, s)) - 1) < TOL:
                continue
            v2 = perp(s, a)
            v3 = perp(s, v2)
            add(wmL[i] & wm_of_vec(v2) & wm_of_vec(v3), 'B')
    for r in M.reps:
        add(contains(r) & wm_of_vec(r), 'C')
    cont = [contains(r) for r in M.reps]
    free = {}
    for i, j, k in itertools.combinations(range(len(M.reps)), 3):
        kk = cont[i] & cont[j] & cont[k]
        if kk.any():
            m = M._tomask(kk)
            if m not in out:
                free[m] = (i, j, k)
    return out, free


def free_realizable(a1, a2, a3):
    """Independent test: is there an orthonormal basis (v1,v2,v3) with
    v_j _|_ a_j ?  Parametrize v1 in a1^perp by (th, ph); then v2 must lie
    in v1^perp, v2 _|_ a2 fixes v2 = perp(v1, a2) (if defined) and v3 = perp(v1,v2);
    solve <a3, v3> = 0.  Dense grid + Nelder-Mead/least squares polish.
    Numerical."""
    from scipy.optimize import least_squares
    _, _, vh = np.linalg.svd(a1.conj()[None, :])
    p, q = vh[1].conj(), vh[2].conj()

    def basis(th, ph):
        v1 = np.cos(th) * p + np.exp(1j * ph) * np.sin(th) * q
        v2 = perp(v1, a2)
        if v2 is None:
            return None
        v3 = perp(v1, v2)
        return v1, v2, v3

    def f(t):
        b = basis(*t)
        if b is None:
            return [0.0, 0.0]   # v1 parallel to a2: then v2,v3 free in a2-perp; v3 = perp(a2,a3) works
        z = np.vdot(a3, b[2])
        return [z.real, z.imag]

    cands = []
    for th in np.linspace(0, np.pi / 2, 91):
        for ph in np.linspace(0, 2 * np.pi, 180, endpoint=False):
            r = f((th, ph))
            cands.append((r[0] ** 2 + r[1] ** 2, th, ph))
    cands.sort()
    for _, th, ph in cands[:10]:
        sol = least_squares(f, [th, ph], xtol=1e-15, ftol=1e-15, gtol=1e-15)
        if np.linalg.norm(sol.fun) < 1e-11:
            b = basis(*sol.x)
            if b is None:
                return True
            v1, v2, v3 = b
            if all(abs(np.vdot(u, w)) < 1e-9 for u, w in [(v1, v2), (v1, v3), (v2, v3)]) and \
               abs(np.vdot(a1, v1)) < 1e-9 and abs(np.vdot(a2, v2)) < 1e-9 and abs(np.vdot(a3, v3)) < 1e-9:
                return True
    return False


if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    do_real = '--realizable' in sys.argv
    rays = library(lib)
    B = bases(rays)
    alice = [[rays[i] for i in B[b]] for b in idx]
    M = Model(alice)
    fixed, free = masks_conservative(M, alice)
    single = [1 << w for w in range(M.nw)]
    cons_cols = maximal(list(fixed) + list(free))
    covered = 0
    for m in cons_cols:
        covered |= m
    allw = (1 << M.nw) - 1
    res = {'lib': lib, 'idx': idx, 'n_fixed_masks': len(fixed), 'n_free_masks': len(free),
           'all_words_covered_conservative': covered == allw}
    v, mu, x = lp(maximal(cons_cols + single), M.nw)
    res['lp_conservative'] = v
    if do_real:
        keep = [m for m, (i, j, k) in free.items() if free_realizable(M.reps[i], M.reps[j], M.reps[k])]
        cols = maximal(list(fixed) + keep)
        cov2 = 0
        for m in cols:
            cov2 |= m
        res['n_free_realizable'] = len(keep)
        res['all_words_covered_realizable'] = cov2 == allw
        v2, _, _ = lp(maximal(cols + single), M.nw)
        res['lp_realizable_projective_with_singletons'] = v2
    print(json.dumps(res), flush=True)
