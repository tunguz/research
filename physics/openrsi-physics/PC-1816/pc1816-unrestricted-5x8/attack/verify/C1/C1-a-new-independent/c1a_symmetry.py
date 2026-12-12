#!/usr/bin/env python3
"""Symmetry / equivalence analysis for claim C1-a-new.

1. Full group of unitaries and antiunitaries (mod phase) mapping the 57-ray library
   onto itself, found by brute force: U is fixed by the image of the standard basis
   (ordered library basis) and of (1,1,1)/sqrt3 (a library ray unbiased to it).
   Each candidate is checked to map every library ray onto a library ray.
   At Phi_3, (U, conj U) and (K, K) preserve every probability, so these maps send
   unblocked Alice subsets to unblocked ones with the same min library cover.
2. Orbits of this group on the 144 unblocked 6-subsets (51 Cabello-containing / 93 not).
3. Unitary-invariant fingerprint (multiset over basis pairs of the 3x3 squared-overlap
   matrix up to row/column permutation, exact Fractions).  Any 5-subset of the 93 with a
   fingerprint different from Cabello's is NOT unitarily/antiunitarily equivalent to it.
Usage: python -B c1a_symmetry.py LIB_CHECK_RESULTS_JSON C1A_RESULTS_JSON OUT_JSON
"""
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import c1a_verify as V   # my own code (library construction)


def unit(u):
    v = V.cvec(u)
    return v / np.linalg.norm(v)


def canon_key(v):
    """phase-canonical rounded key of a unit vector (first entry with |.|>1e-6 made real>0)."""
    k = next(i for i in range(3) if abs(v[i]) > 1e-6)
    v = v * (abs(v[k]) / v[k])
    return tuple(np.round(np.concatenate([v.real, v.imag]), 6) + 0.0)


def main(lib_json, res_json, out):
    rays, H, Bz, bases = V.build_library()
    lb = V.map_lib_check_indexing(rays, bases, lib_json)
    n = len(rays)
    U = np.array([unit(r) for r in rays])            # rows = unit vectors
    key2ray = {canon_key(U[i]): i for i in range(n)}
    assert len(key2ray) == n
    basis_index = {frozenset(t): x for x, t in enumerate(lb)}

    perms = set()
    ops = []
    for x in range(22):
        for order in itertools.permutations(lb[x]):
            R = np.array([U[i] for i in order]).T       # columns = images of e1,e2,e3
            for t in range(n):
                c = np.sqrt(3) * (R.conj().T @ U[t])
                if not np.allclose(np.abs(c), 1, atol=1e-9):
                    continue
                M = R @ np.diag(c)                      # M e_i = c_i r_i, M (1,1,1) = sqrt3 t
                assert np.allclose(M.conj().T @ M, np.eye(3), atol=1e-9)
                for anti in (False, True):
                    img = []
                    ok = True
                    for i in range(n):
                        v = M @ (U[i].conj() if anti else U[i])
                        kk = canon_key(v)
                        if kk not in key2ray:
                            ok = False
                            break
                        img.append(key2ray[kk])
                    if ok:
                        p = tuple(img)
                        if p not in perms:
                            perms.add(p)
                            ops.append((M, anti))
    # induced permutations of the 22 bases (Alice side)
    bperms = set()
    for p in perms:
        bp = tuple(basis_index[frozenset(p[i] for i in lb[x])] for x in range(22))
        bperms.add(bp)
    # sanity: every map must preserve exact bilinear-zero relations up to the conjugate
    # pairing (Alice by M, Bob by conj M): check orthogonality H preserved
    for p in perms:
        for i in range(n):
            for j in range(n):
                assert H[i, j] == H[p[i], p[j]]
    n_unitary = sum(1 for _, a in ops if not a)
    print('ray symmetries (mod phase):', len(perms), 'unitary:', n_unitary,
          'induced basis perms:', len(bperms), flush=True)

    # check physical invariance of the Alice/Bob structure: Alice maps by M, Bob by conj(M)
    # (antiunitary: Alice v->M conj v, Bob w->conj(M) conj w).  bilinear zero preserved:
    bad = 0
    for M, anti in ops[:50]:
        for i in range(n):
            for j in range(n):
                a = M @ (U[i].conj() if anti else U[i])
                b = M.conj() @ (U[j].conj() if anti else U[j])
                if (abs(np.dot(a, b)) < 1e-9) != Bz[i, j]:
                    bad += 1
    assert bad == 0

    rows = json.load(open(res_json))['rows']
    unb = [tuple(r['alice']) for r in rows]
    cabflag = {tuple(r['alice']): r['contains_cabello'] for r in rows}
    unbset = set(unb)

    def orbit_of(S):
        return frozenset(tuple(sorted(bp[x] for x in S)) for bp in bperms)

    orbits = []
    seen = set()
    for S in unb:
        if S in seen:
            continue
        o = orbit_of(S)
        assert o <= unbset, 'symmetry maps an unblocked subset to a blocked one?'
        seen |= o
        orbits.append(sorted(o))
    orb_info = [{'size': len(o), 'rep': list(o[0]),
                 'contains_cabello': cabflag[o[0]],
                 'flags_constant': len({cabflag[s] for s in o}) == 1} for o in orbits]
    cab5 = [(0, 10, 13, 18, 21), (0, 11, 14, 16, 19), (0, 12, 15, 17, 20)]
    cab_orbit = orbit_of(cab5[0])
    print('orbits on 144:', [(i['size'], i['contains_cabello']) for i in orb_info], flush=True)

    # ---------------- exact fingerprints
    def sqov(i, j):
        return Fraction(V.znorm(V.herm(rays[i], rays[j])), V.nrm2(rays[i]) * V.nrm2(rays[j]))

    P = list(itertools.permutations(range(3)))

    def pair_canon(x, y):
        A = [[sqov(lb[x][a], lb[y][b]) for b in range(3)] for a in range(3)]
        return min(tuple(A[p[a]][q[b]] for a in range(3) for b in range(3)) for p in P for q in P)

    def fp(S):
        return tuple(sorted(pair_canon(x, y) for x, y in itertools.combinations(S, 2)))

    fcab = fp(cab5[0])
    assert all(fp(c) == fcab for c in cab5)
    all5_match = [list(c) for c in itertools.combinations(range(22), 5) if fp(c) == fcab]
    non = [S for S in unb if not cabflag[S]]
    hits = []
    for S in non:
        for c in itertools.combinations(S, 5):
            if fp(c) == fcab:
                hits.append([list(S), list(c)])
    fp6 = {}
    for S in unb:
        fp6.setdefault(fp(S), []).append(S)
    rep = {'n_ray_symmetries_mod_phase': len(perms), 'n_unitary': n_unitary,
           'n_antiunitary': len(perms) - n_unitary,
           'n_induced_basis_perms': len(bperms),
           'cabello_5subsets_one_orbit': set(cab5) <= cab_orbit and len(cab_orbit) == 3,
           'orbits_on_144': orb_info,
           'n_orbits_noncabello': sum(1 for i in orb_info if not i['contains_cabello']),
           'n_orbits_cabello': sum(1 for i in orb_info if i['contains_cabello']),
           'library_5subsets_with_cabello_fingerprint': all5_match,
           'noncabello_6subsets_containing_a_5subset_with_cabello_fingerprint': hits,
           'n_distinct_6fingerprints_on_144': len(fp6),
           'n_distinct_6fingerprints_noncabello': len({fp(S) for S in non})}
    json.dump(rep, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in rep.items() if k != 'orbits_on_144'}, indent=1))


if __name__ == '__main__':
    main(*sys.argv[1:4])
