"""Stabiliser of an Alice configuration inside the library symmetry group
(monomial unitaries with root-of-unity phases, optionally composed with
complex conjugation; search/orbit_sweep.group_perms), and its action on
words.  These maps fix G = I and preserve orthogonality, so they map
POVM-feasible word sets to POVM-feasible word sets."""
import itertools
import os
import sys

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS   # noqa: E402
import orbit_sweep as OS     # noqa: E402


def group_ray_perms(lib):
    LS.init(lib)
    rays, bases = LS.RAYS, LS.BASES
    r = OS.ROOTS[lib]
    index = {OS.key(v): i for i, v in enumerate(rays)}
    zeta = np.exp(2j * np.pi / r)
    out, seen = [], set()
    for P in itertools.permutations(range(3)):
        for a in range(r):
            for b in range(r):
                for cj in (False, True):
                    D = np.array([1, zeta ** a, zeta ** b])
                    try:
                        rp = tuple(index[OS.key(D * (np.conj(v) if cj else v)[list(P)])] for v in rays)
                    except KeyError:
                        continue
                    if rp not in seen:
                        seen.add(rp)
                        out.append(rp)
    return out


def word_perms(lib, idx):
    """Word permutations (as index lists over itertools.product(range(3), repeat=m))
    induced by the stabiliser of the basis set idx."""
    LS.init(lib)
    bases = [tuple(LS.BASES[b]) for b in idx]
    bset = {frozenset(B): x for x, B in enumerate(bases)}
    m = len(idx)
    words = list(itertools.product(range(3), repeat=m))
    widx = {w: i for i, w in enumerate(words)}
    perms, seen = [], set()
    for rp in group_ray_perms(lib):
        xmap = {}
        ok = True
        for x, B in enumerate(bases):
            img = frozenset(rp[r] for r in B)
            if img not in bset:
                ok = False
                break
            xmap[x] = bset[img]
        if not ok:
            continue
        wp = []
        for w in words:
            w2 = [None] * m
            for x, o in enumerate(w):
                r = bases[x][o]
                x2 = xmap[x]
                w2[x2] = bases[x2].index(rp[r])
            wp.append(widx[tuple(w2)])
        key = tuple(wp)
        if key not in seen:
            seen.add(key)
            perms.append(wp)
    return perms


def apply_perm(mask, wp):
    out = 0
    x = mask
    while x:
        low = x & -x
        out |= 1 << wp[low.bit_length() - 1]
        x ^= low
    return out
