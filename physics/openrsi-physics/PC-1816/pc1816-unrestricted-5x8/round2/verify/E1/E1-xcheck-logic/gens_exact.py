"""Independent EXACT rebuild of the generator data used by the E1 cross-checks
(audit of claim E1-xcheck).  Exact arithmetic in Z[zeta], zeta = exp(i pi/3),
elements a + b*zeta stored as integer pairs (zeta^2 = zeta - 1).

1. Read Alice's 18 steered rays from core.Engine().C.rays, express each entry
   as a sixth root of unity (after fixing the global phase) and compare with the
   exponent table published in the track's results.json.
2. Special lines: all common perpendiculars conj(a x b) of two non-parallel
   Alice rays (any two slots, same basis or not), deduplicated exactly
   (u || v  iff  u x v = 0).  Planes: a^perp for each distinct Alice ray.
3. Masks: line v hits word w iff <r, v> = 0 exactly for some ray r of w;
   plane a^perp hits w iff a is a ray of w.  Compare with Engine().masks
   (multiset equality) -- this tests that the generator set behind BOTH the
   core SOCP path and the cvxpy cross-check path is complete and correct.
4. Completeness argument check: every rank-one term v v^dag annihilating >= 2
   non-parallel Alice rays is one of the special lines (by construction), so
   the list is complete iff it contains all pairwise perpendiculars.
5. Symmetries: enumerate all 3! * 6 * 6 * 2 monomial (anti)unitaries
   P diag(1, zeta^a, zeta^b) (optionally after complex conjugation), keep those
   mapping the set of Alice bases onto itself, and compare the induced word
   permutations with Engine().wperms (the group used for orbit reduction).
   Also check each wperm maps the mask multiset onto itself.
"""
import itertools
import json
import os
import sys
import time

TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
sys.path.insert(0, TR)
import numpy as np  # noqa: E402

# ---- Z[zeta] arithmetic ----
Z6 = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]   # zeta^k


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c + b * d)


def conj(x):
    a, b = x
    return (a + b, -b)


def iszero(x):
    return x[0] == 0 and x[1] == 0


def inner(u, v):            # <u, v> = sum conj(u_i) v_i
    s = (0, 0)
    for a, b in zip(u, v):
        s = add(s, mul(conj(a), b))
    return s


def cross(u, v):
    return (sub(mul(u[1], v[2]), mul(u[2], v[1])),
            sub(mul(u[2], v[0]), mul(u[0], v[2])),
            sub(mul(u[0], v[1]), mul(u[1], v[0])))


def perp(u, v):             # conj(u x v): orthogonal to u and v
    return tuple(conj(c) for c in cross(u, v))


def parallel(u, v):
    return all(iszero(c) for c in cross(u, v))


def nonzero(u):
    return not all(iszero(c) for c in u)


def to_complex(x):
    z = np.exp(1j * np.pi / 3)
    return x[0] + x[1] * z


def main():
    t0 = time.time()
    import core
    eng = core.Engine()
    C = eng.C
    out = {}
    # ---- 1. rays as sixth-root exponents ----
    exps = []
    for r in C.rays:
        r = np.asarray(r, dtype=complex)
        ph = r[0] / abs(r[0])
        rr = r / ph * np.sqrt(3)
        ks = []
        for c in rr:
            assert abs(abs(c) - 1) < 1e-9, 'ray entry not unimodular'
            k = int(round(np.angle(c) / (np.pi / 3))) % 6
            assert abs(c - np.exp(1j * np.pi * k / 3)) < 1e-9
            ks.append(k)
        exps.append(ks)
    res = json.load(open(os.path.join(TR, 'results.json')))
    pub = res['configuration']['bases_sixth_root_exponents']
    pub_flat = [list(map(int, k)) for B in pub for k in B]
    out['rays_match_published_exponents'] = (pub_flat == exps)
    out['ray_exponents_from_engine'] = exps
    rays = [tuple(Z6[k] for k in ks) for ks in exps]
    nslot = len(rays)
    m = C.m
    slot = C.slot
    words = C.words
    assert len(words) == 3 ** m
    # Alice bases orthonormal exactly
    for x in range(m):
        for o1, o2 in itertools.combinations(range(3), 2):
            assert iszero(inner(rays[3 * x + o1], rays[3 * x + o2]))
    # cross-setting orthogonality / parallelism
    cross_orth = sum(1 for s, t in itertools.combinations(range(nslot), 2)
                     if slot[s][0] != slot[t][0] and iszero(inner(rays[s], rays[t])))
    cross_par = sum(1 for s, t in itertools.combinations(range(nslot), 2)
                    if slot[s][0] != slot[t][0] and parallel(rays[s], rays[t]))
    out['cross_setting_orthogonal_pairs'] = cross_orth
    out['cross_setting_parallel_pairs'] = cross_par
    # ---- 2. special lines ----
    lines = []
    for s, t in itertools.combinations(range(nslot), 2):
        if parallel(rays[s], rays[t]):
            continue
        v = perp(rays[s], rays[t])
        assert nonzero(v)
        if not any(parallel(v, u) for u in lines):
            lines.append(v)
    distinct = []
    for r in rays:
        if not any(parallel(r, u) for u in distinct):
            distinct.append(r)
    # incidences
    inc = [[s for s in range(nslot) if iszero(inner(rays[s], v))] for v in lines]
    from collections import Counter
    inc_hist = Counter()
    for v, I in zip(lines, inc):
        isray = any(parallel(v, r) for r in rays)
        nb = len(set(slot[s][0] for s in I))
        inc_hist[('alice_ray' if isray else 'line', len(I), nb)] += 1
    out['n_lines_exact'] = len(lines)
    out['n_planes_exact'] = len(distinct)
    out['line_incidence_hist'] = {'%s/inc%d/bases%d' % k: v for k, v in sorted(inc_hist.items())}
    # ---- 3. masks ----
    fix = [[0] * 3 for _ in range(m)]
    for i, w in enumerate(words):
        for x, o in enumerate(w):
            fix[x][o] |= 1 << i
    lmask = []
    for I in inc:
        h = 0
        for s in I:
            x, o = slot[s]
            h |= fix[x][o]
        lmask.append(h)
    pmask = []
    for a in distinct:
        h = 0
        for s in range(nslot):
            if parallel(rays[s], a):
                x, o = slot[s]
                h |= fix[x][o]
        pmask.append(h)
    exact = Counter(lmask + pmask)
    eng_c = Counter(eng.masks)
    out['engine_n_lines'] = eng.nl
    out['engine_n_generators'] = eng.ng
    out['mask_multiset_equal'] = (exact == eng_c)
    out['engine_line_masks_equal_exact_line_masks'] = (Counter(eng.masks[:eng.nl]) == Counter(lmask))
    out['engine_plane_masks_equal_exact_plane_masks'] = (Counter(eng.masks[eng.nl:]) == Counter(pmask))
    out['masks_all_distinct'] = (len(set(eng.masks)) == len(eng.masks))
    # also check engine line vectors equal exact lines (up to phase) in the same order
    zl = [np.array([to_complex(c) for c in v]) for v in lines]
    match = 0
    for g in range(eng.nl):
        v = np.asarray(eng.lines[g])
        if any(abs(abs(np.vdot(v, u / np.linalg.norm(u))) - 1) < 1e-9 for u in zl):
            match += 1
    out['engine_lines_matched_to_exact'] = match
    # planes: engine plane basis spans a^perp of the matching ray
    pm = 0
    for p in range(len(eng.planes)):
        U = np.asarray(eng.planes[p])
        mk = eng.masks[eng.nl + p]
        j = pmask.index(mk)
        a = np.array([to_complex(c) for c in distinct[j]])
        a = a / np.linalg.norm(a)
        if np.linalg.norm(a.conj() @ U) < 1e-9 and abs(np.linalg.det(U.conj().T @ U) - 1) < 1e-9:
            pm += 1
    out['engine_planes_matched_to_exact'] = pm
    # ---- 5. symmetries ----
    widx = {tuple(w): i for i, w in enumerate(words)}
    ray_of = {}
    found = set()
    for P in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                D = [Z6[0], Z6[a], Z6[b]]
                for cj in (False, True):
                    img = []
                    ok = True
                    for s in range(nslot):
                        r = rays[s]
                        if cj:
                            r = tuple(conj(c) for c in r)
                        r = tuple(mul(D[i], r[i]) for i in range(3))
                        r = tuple(r[P.index(i)] for i in range(3))     # permutation matrix rows
                        t = [u for u in range(nslot) if parallel(rays[u], r)]
                        if len(t) != 1:
                            ok = False
                            break
                        img.append(t[0])
                    if not ok:
                        continue
                    xmap = {}
                    for s, t in enumerate(img):
                        if xmap.setdefault(slot[s][0], slot[t][0]) != slot[t][0]:
                            ok = False
                            break
                    if not ok or len(set(xmap.values())) != m:
                        continue
                    wp = []
                    for w in words:
                        w2 = [None] * m
                        for x, o in enumerate(w):
                            s = slot.index((x, o))
                            x2, o2 = slot[img[s]]
                            w2[x2] = o2
                        wp.append(widx[tuple(w2)])
                    found.add(tuple(wp))
    eng_set = set(tuple(p) for p in eng.wperms)
    out['n_symmetry_wperms_exact'] = len(found)
    out['n_engine_wperms'] = len(eng.wperms)
    out['engine_wperms_subset_of_exact_geometric'] = eng_set <= found
    out['wperms_sets_equal'] = (eng_set == found)
    out['identity_in_engine_wperms'] = tuple(range(len(words))) in eng_set
    # closure under composition
    comp_ok = all(tuple(p[q[i]] for i in range(len(words))) in eng_set for p in eng_set for q in eng_set)
    out['engine_wperms_closed_under_composition'] = comp_ok
    mask_set = Counter(eng.masks)
    mp_ok = all(Counter(eng.apply_wperm(mk, p) for mk in eng.masks) == mask_set for p in eng.wperms)
    out['every_wperm_maps_mask_multiset_to_itself'] = mp_ok
    # word orbits
    out['n_word_orbits_engine'] = len(eng.orbits)
    out['orbit_sizes_engine'] = sorted(Counter(len(o) for o in eng.orbits).items())
    out['orbit_reps_engine'] = [list(words[o[0]]) for o in eng.orbits[:8]]
    out['orbit_2_4_6_sizes'] = [len(eng.orbits[i]) for i in (2, 4, 6)]
    out['time_s'] = time.time() - t0
    json.dump(out, open('gens_exact.json', 'w'), indent=1, default=str)
    for k, v in out.items():
        if k != 'ray_exponents_from_engine':
            print(k, v)


if __name__ == '__main__':
    main()
