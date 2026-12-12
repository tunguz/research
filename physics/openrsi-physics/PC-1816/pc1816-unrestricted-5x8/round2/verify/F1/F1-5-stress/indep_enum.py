#!/usr/bin/env python3
"""Independent re-enumeration (no symmetry reduction) of all closed word sets
with >= THETA words for the seven-basis Fourier configuration, with masks and
the symmetry group rebuilt from scratch.  Word indexing is taken from the
track's Setup (only for comparison with its representatives); rays are rebuilt
independently and matched.

Usage: indep_enum.py THETA out.json
"""
import itertools
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
sys.path.insert(0, LAND)


def main():
    theta = int(sys.argv[1])
    out = sys.argv[2]
    t0 = time.time()
    from fl_common import Setup, NW
    S = Setup()
    C = S.C
    rays = [np.asarray(a, dtype=complex) for a in C.rays]
    slot = C.slot
    words = C.words
    m = C.m
    assert m == 7 and len(words) == 3 ** 7
    rep = {}

    # ---------------- independent construction of the configuration
    zeta = np.exp(2j * np.pi / 6)
    w3 = np.exp(2j * np.pi / 3)
    F = np.array([[w3 ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
    mine = [[np.eye(3)[:, k].astype(complex) for k in range(3)]]
    for b in range(6):
        Mb = np.diag([1, 1, zeta ** b]) @ F
        mine.append([Mb[:, k] for k in range(3)])

    def same(a, b, tol=1e-9):
        return abs(abs(np.vdot(a, b)) - 1) < tol

    def basis_match(B1, B2):
        return all(any(same(a, b) for b in B2) for a in B1)

    for conj in (False, True):
        mm = [[np.conj(v) if conj else v for v in B] for B in mine]
        ok = all(any(basis_match(B, B2) for B2 in mm) for B in C.alice) and \
            all(any(basis_match(B2, B) for B in C.alice) for B2 in mm)
        rep['config_matches_stdbasis_plus_diag(1,1,zeta^b)F' + ('_conj' if conj else '')] = bool(ok)
    # orthonormality
    rep['orthonormal'] = bool(all(abs(np.vdot(a, b)) < 1e-12 for B in C.alice for a, b in itertools.combinations(B, 2)))

    # distinct rays
    distinct = []
    for a in rays:
        if not any(same(a, c) for c in distinct):
            distinct.append(a)
    rep['n_distinct_rays'] = len(distinct)

    # ---------------- independent special lines (all non-parallel pairs, any settings)
    cands = []
    for i, j in itertools.combinations(range(len(rays)), 2):
        a, b = rays[i], rays[j]
        if same(a, b):
            continue
        v = np.conj(np.cross(a, b))
        v = v / np.linalg.norm(v)
        assert abs(np.vdot(a, v)) < 1e-12 and abs(np.vdot(b, v)) < 1e-12
        cands.append(v)
    lines = []
    for v in cands:
        if not any(same(v, w) for w in lines):
            lines.append(v)
    rep['n_lines'] = len(lines)

    # word masks as python ints
    fix = {}
    for s, (x, o) in enumerate(slot):
        msk = 0
        for i, w in enumerate(words):
            if w[x] == o:
                msk |= 1 << i
        fix[s] = msk

    def hit(v):
        h = 0
        for s, a in enumerate(rays):
            if abs(np.vdot(a, v)) < 1e-9:
                h |= fix[s]
        return h

    def cont(a):
        h = 0
        for s, b in enumerate(rays):
            if same(a, b):
                h |= fix[s]
        return h

    masks = [hit(v) for v in lines] + [cont(a) for a in distinct]
    rep['n_generators'] = len(masks)
    rep['masks_equal_as_sets_to_track'] = (set(masks) == set(S.masks))
    rep['masks_equal_in_order_to_track'] = (masks == list(S.masks))
    rep['n_distinct_masks'] = len(set(masks))
    # incidence histogram
    inc = []
    for v in lines:
        I = [s for s, a in enumerate(rays) if abs(np.vdot(a, v)) < 1e-9]
        inc.append((len(I), len(set(slot[s][0] for s in I))))
    from collections import Counter
    rep['line_incidence_hist'] = {'%d/%d' % k: c for k, c in sorted(Counter(inc).items())}
    print('setup done %.1fs' % (time.time() - t0), rep, flush=True)

    # ---------------- BFS over all closed sets (no symmetry)
    gm = sorted(set(masks))
    allsets = {}
    frontier = []
    for g in gm:
        c = g.bit_count()
        if c >= theta and g not in allsets:
            allsets[g] = c
            frontier.append(g)
    lev = 1
    while frontier:
        new = []
        for T in frontier:
            for g in gm:
                X = T & g
                if X == T:
                    continue
                if X in allsets:
                    continue
                c = X.bit_count()
                if c >= theta:
                    allsets[X] = c
                    new.append(X)
        lev += 1
        print('level', lev, 'new', len(new), 'total', len(allsets), '%.0fs' % (time.time() - t0), flush=True)
        frontier = new
    rep['n_closed_sets_total'] = len(allsets)
    rep['max_size'] = max(allsets.values())

    # ---------------- independent symmetry group: monomial (anti)unitaries
    def ray_idx(v):
        for s, a in enumerate(rays):
            if same(a, v, 1e-8):
                return s
        return None

    roots = [np.exp(2j * np.pi * k / 36) for k in range(36)]
    group = []
    seenwp = set()
    for P in itertools.permutations(range(3)):
        Pm = np.eye(3)[list(P)]
        for z2 in roots:
            for z3 in roots:
                U = Pm @ np.diag([1, z2, z3])
                for cj in (False, True):
                    img = []
                    for s, a in enumerate(rays):
                        t = ray_idx(U @ (np.conj(a) if cj else a))
                        if t is None:
                            break
                        img.append(t)
                    if len(img) != len(rays):
                        continue
                    xmap = {}
                    good = True
                    for s, t in enumerate(img):
                        if xmap.setdefault(slot[s][0], slot[t][0]) != slot[t][0]:
                            good = False
                            break
                    if not good:
                        continue
                    widx = {w: i for i, w in enumerate(words)}
                    wp = np.empty(len(words), dtype=np.int64)
                    for i, w in enumerate(words):
                        w2 = [None] * m
                        for x, o in enumerate(w):
                            s = slot.index((x, o))
                            x2, o2 = slot[img[s]]
                            w2[x2] = o2
                        wp[i] = widx[tuple(w2)]
                    key = wp.tobytes()
                    if key in seenwp:
                        continue
                    seenwp.add(key)
                    group.append(wp)
    rep['group_order_monomial_36th_roots'] = len(group)
    print('group', len(group), '%.0fs' % (time.time() - t0), flush=True)
    # check: group maps generator masks to generator masks
    NWb = len(words)

    def int_to_bool(x):
        b = np.frombuffer(x.to_bytes((NWb + 7) // 8, 'little'), dtype=np.uint8)
        return np.unpackbits(b, bitorder='little')[:NWb].astype(bool)

    def bool_to_int(arr):
        return int.from_bytes(np.packbits(arr, bitorder='little').tobytes(), 'little')

    mset = set(masks)
    okmap = True
    for wp in group:
        for g in masks:
            b = int_to_bool(g)
            img = np.zeros(NWb, dtype=bool)
            img[wp[np.nonzero(b)[0]]] = True
            if bool_to_int(img) not in mset:
                okmap = False
    rep['group_preserves_generator_masks'] = okmap

    # ---------------- orbits
    visited = set()
    orbit_sizes = []
    orbit_reps = []
    for T in sorted(allsets, key=lambda x: (-allsets[x], x)):
        if T in visited:
            continue
        b = int_to_bool(T)
        idx = np.nonzero(b)[0]
        orb = set()
        for wp in group:
            img = np.zeros(NWb, dtype=bool)
            img[wp[idx]] = True
            orb.add(bool_to_int(img))
        for X in orb:
            assert X in allsets, 'image of closed set not closed?'
        visited |= orb
        orbit_sizes.append(len(orb))
        orbit_reps.append(T)
    rep['n_orbits'] = len(orbit_sizes)
    rep['orbit_size_hist'] = {str(k): v for k, v in sorted(Counter(orbit_sizes).items())}
    print('orbits', len(orbit_sizes), '%.0fs' % (time.time() - t0), flush=True)

    # ---------------- compare with the track's representatives
    cmp = {}
    for name in ('closed_600.npz',):
        d = np.load(os.path.join(LAND, name))
        packed, sizes = d['packed'], d['sizes']
        their = []
        for r in packed:
            b = np.unpackbits(r)[:NWb].astype(bool)
            their.append(bool_to_int(b))
        inmine = sum(1 for x in their if x in allsets)
        # each orbit hit exactly once?
        orbit_id = {}
        for k, T in enumerate(orbit_reps):
            b = int_to_bool(T)
            idx = np.nonzero(b)[0]
            for wp in group:
                img = np.zeros(NWb, dtype=bool)
                img[wp[idx]] = True
                orbit_id[bool_to_int(img)] = k
        hits = Counter(orbit_id.get(x, -1) for x in their)
        cmp[name] = {'n_reps': len(their), 'reps_closed_and_found': inmine,
                     'orbits_hit': len([k for k in hits if k >= 0]),
                     'max_reps_per_orbit': max(hits.values()),
                     'reps_not_in_any_orbit': hits.get(-1, 0),
                     'sizes_match': bool(all(int(sizes[i]) == their[i].bit_count() for i in range(len(their))))}
    rep['compare'] = cmp
    # sizes of the largest orbits
    rep['largest_sizes'] = sorted((allsets[T] for T in orbit_reps), reverse=True)[:30]
    rep['time_s'] = time.time() - t0
    json.dump(rep, open(out, 'w'), indent=1, default=str)
    print(json.dumps(rep, indent=1, default=str))


if __name__ == '__main__':
    main()
