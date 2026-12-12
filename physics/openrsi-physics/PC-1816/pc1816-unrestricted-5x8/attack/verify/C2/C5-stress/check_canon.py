#!/usr/bin/env python3
"""C5 stress test, step 3 (light): independent symmetry / canonicalization
checks and positive controls on the recorded bounds.

(a) Rebuild the symmetry group of each library with my own code that keeps the
    RAY permutations, verify each one preserves |<a_i,a_j>| for all ray pairs
    and maps bases to bases, and compare the induced basis permutations with
    the track's group_perms.
(b) Recompute the canonical sixth-basis extensions of the track's parent lists
    with an independent canonical form and compare with ext6_<lib>_list.json.
(c) Coverage: number of canonical sixth-basis extensions of ALL near-misses
    (search/results/orbits_<lib>.json 'near') versus the tested ones.
(d) Positive controls on recorded bounds: every tested 6-configuration that
    contains a symmetric image of a 5-configuration with a known k-setting
    construction must have recorded bound <= k (u12 [0,19,25,47,53]: 9
    projective settings; real2 [0,22,23,24,25]: 11 settings (review);
    e57 [0,10,13,18,21] (Cabello): 9 -> checked on cg_e57_six.jsonl).
"""
import itertools
import json
import os
import sys

import numpy as np

SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
import common  # noqa
import library_sweep as LS
import orbit_sweep as OS

R = SURV + '/results'
OUT = os.path.dirname(os.path.abspath(__file__))
rep = {}


def my_group(lib):
    LS.init(lib)
    rays = np.array(LS.RAYS)
    bases = LS.BASES
    r = OS.ROOTS[lib]
    zeta = np.exp(2j * np.pi / r)
    # ray lookup by exact projective equality (|<u,v>| = 1), no rounding keys
    rayperms, bperms = [], []
    bidx = {tuple(sorted(b)): j for j, b in enumerate(bases)}
    for P in itertools.permutations(range(3)):
        for a in range(r):
            for b in range(r):
                for cj in (False, True):
                    D = np.array([1, zeta ** a, zeta ** b])
                    W = (np.conj(rays) if cj else rays)[:, list(P)] * D[None, :]
                    ov = np.abs(W.conj() @ rays.T)          # |<g(a_i), a_j>|
                    hit = np.abs(ov - 1) < 1e-9
                    if not (hit.sum(axis=1) == 1).all():
                        continue
                    rp = hit.argmax(axis=1)
                    bp = []
                    ok = True
                    for B in bases:
                        k = tuple(sorted(int(rp[i]) for i in B))
                        if k not in bidx:
                            ok = False
                            break
                        bp.append(bidx[k])
                    if not ok:
                        continue
                    rayperms.append(rp)
                    bperms.append(tuple(bp))
    # verify Gram moduli preserved
    G = np.abs(rays.conj() @ rays.T)
    bad = 0
    for rp in rayperms:
        if np.max(np.abs(G[np.ix_(rp, rp)] - G)) > 1e-9:
            bad += 1
    ub = sorted(set(bperms))
    return np.array(ub, dtype=np.int32), len(rayperms), bad


def canon(c, perms):
    img = np.sort(perms[:, list(c)], axis=1)
    return min(tuple(int(x) for x in row) for row in img)


for lib in ['u12', 'real2', 'gauss2', 'e57']:
    mine, nmaps, bad = my_group(lib)
    theirs = OS.group_perms(LS.RAYS, LS.BASES, OS.ROOTS[lib])
    same = set(map(tuple, mine.tolist())) == set(map(tuple, theirs.tolist()))
    r = {'maps_found': nmaps, 'maps_not_preserving_gram': bad, 'distinct_basis_perms_mine': len(mine),
         'distinct_basis_perms_track': len(theirs), 'same_group': same, 'nbases': len(LS.BASES)}
    if lib != 'e57':
        L = json.load(open(R + '/ext6_%s_list.json' % lib))
        par = [tuple(p) for p in L['near']]
        ext = set()
        for p in par:
            for b in range(len(LS.BASES)):
                if b not in p:
                    ext.add(canon(tuple(sorted(p + (b,))), mine))
        tl = set(tuple(c) for c in L['canonical'])
        r['recount_canonical'] = len(ext)
        r['track_canonical'] = len(tl)
        r['recount_equals_track'] = ext == tl
        near = [tuple(i) for i, lp, k in json.load(open(OS.__file__.replace('orbit_sweep.py', 'results/orbits_%s.json' % lib)))['near']]
        allx = set()
        for p in near:
            for b in range(len(LS.BASES)):
                if b not in p:
                    allx.add(canon(tuple(sorted(p + (b,))), mine))
        r['near_misses_total'] = len(near)
        r['parents_used'] = len(par)
        r['canonical_ext_of_all_near_misses'] = len(allx)
        r['tested_subset_of_all'] = tl <= allx
    rep[lib] = r
    print(lib, r, flush=True)

# (d) positive controls
def contains_image(c6, good5, perms):
    g = canon(good5, perms)
    for sub in itertools.combinations(c6, 5):
        if canon(sub, perms) == g:
            return True
    return False


def best_lbs(files):
    best = {}
    for fn in files:
        p = R + '/' + fn
        if not os.path.exists(p):
            continue
        for l in open(p):
            x = json.loads(l)
            if x.get('err') or x.get('lb') is None:
                continue
            k = tuple(x['idx'])
            best[k] = max(best.get(k, -1), x['lb'])
    return best


ctrl = {}
for lib, good, k, files in [('u12', (0, 19, 25, 47, 53), 9, ['cg_ext6_u12.jsonl', 'fast_ext6_u12.jsonl']),
                            ('real2', (0, 22, 23, 24, 25), 11, ['cg_ext6_real2.jsonl']),
                            ('e57', (0, 10, 13, 18, 21), 9, ['cg_e57_six.jsonl'])]:
    LS.init(lib)
    perms, _, _ = my_group(lib)
    best = best_lbs(files)
    hits = {c: v for c, v in best.items() if contains_image(c, good, perms)}
    viol = {str(list(c)): v for c, v in hits.items() if v > k + 1e-6}
    ctrl[lib] = {'good5': list(good), 'known_upper': k, 'n_configs_containing_it': len(hits),
                 'max_recorded_lb': max(hits.values()) if hits else None, 'violations': viol}
    print('control', lib, ctrl[lib], flush=True)
rep['positive_controls_recorded'] = ctrl
json.dump(rep, open(OUT + '/canon_and_controls.json', 'w'), indent=1)
