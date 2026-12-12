#!/usr/bin/env python3
"""Adversarial probe of the interpretive part of claim C1-a-new:
"the 93 unblocked 6-subsets containing no Cabello 5-subset are configurations
other than Cabello's".

(1) Orbits of the 144 / 51 / 93 under the symmetry group of the two-party
    library problem: Alice alpha -> U alpha, Bob beta -> conj(U) beta with U a
    monomial matrix with sixth-root phases, and global complex conjugation of
    both parties.  (Checks that the unblocked set is invariant.)
(2) Alice-side unitary/antiunitary invariants: is ANY 5-subset of any of the
    93 six-subsets equivalent (under an arbitrary, not necessarily library-
    preserving, unitary or antiunitary map) to a Cabello 5-subset?  Uses the
    exact squared-overlap pattern (a necessary condition for equivalence);
    candidates passing it are tested further with Bargmann triple invariants.
Exact arithmetic throughout (imports only the arithmetic/library helpers of
indep_unblocked6.py in this folder).

Usage: python -B structure_probe.py OUT.json
"""
import itertools
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import indep_unblocked6 as I   # noqa: E402


def main(out):
    here = Path(__file__).resolve().parent
    res = json.load(open(here / 'indep_unblocked6_results.json'))
    rays, bm, Bz = I.build_library()
    perm = I.lib_check_order(rays, bm, here.parents[3] / 'attack' / 'povm' / 'verify' / 'lib_check_results.json')
    bases = [bm[perm[k]] for k in range(22)]
    ray_index = {r: i for i, r in enumerate(rays)}
    basis_index = {frozenset(b): k for k, b in enumerate(bases)}
    unb6 = [tuple(r['alice']) for r in res['records']]
    cab = [tuple(c) for c in res['unblocked_5_subsets']]
    non = [S for S in unb6 if not any(set(c) <= set(S) for c in cab)]
    withc = [S for S in unb6 if any(set(c) <= set(S) for c in cab)]
    rep = {'n144': len(unb6), 'n_with_cabello': len(withc), 'n_non': len(non)}

    # ---------------- (1) symmetry group action on Alice bases
    group = []
    for p in itertools.permutations(range(3)):
        for k in itertools.product(range(6), repeat=3):
            if k[0] != 0:
                continue                       # global phase is trivial on rays
            for c in (0, 1):
                def act(u, p=p, k=k, c=c):
                    v = [I.zmul(I.ROOTS[k[i]], u[p[i]]) for i in range(3)]
                    if c:
                        v = [I.zconj(x) for x in v]
                    return I.canon(tuple(v))
                bmap = []
                for b in bases:
                    img = frozenset(ray_index[act(rays[i])] for i in b)
                    bmap.append(basis_index[img])
                group.append(tuple(bmap))
    gset = sorted(set(group))
    rep['group_elements_acting_on_bases'] = len(gset)

    def orbit_reps(subsets):
        seen, orbits = set(), []
        sset = set(subsets)
        for S in subsets:
            if S in seen:
                continue
            orb = {tuple(sorted(g[x] for x in S)) for g in gset}
            assert orb <= sset, 'family not invariant under the group'
            seen |= orb
            orbits.append((min(orb), len(orb)))
        return orbits
    o144 = orbit_reps(unb6)
    onon = orbit_reps(non)
    owc = orbit_reps(withc)
    rep['orbits_144'] = [[list(r), n] for r, n in o144]
    rep['orbits_non_cabello'] = [[list(r), n] for r, n in onon]
    rep['orbits_with_cabello'] = [[list(r), n] for r, n in owc]
    rep['orbit_of_example_0_10_11_12_16_19'] = [
        [list(r), n] for r, n in onon
        if (0, 10, 11, 12, 16, 19) in {tuple(sorted(g[x] for x in r)) for g in gset}]

    # composition by basis type: 0 = standard, 1..9 = two-nonzero, 10..21 = three-nonzero
    def typ(x):
        return 'std' if x == 0 else ('two' if x <= 9 else 'three')
    rep['type_composition_non'] = dict(Counter(
        str(sorted(Counter(typ(x) for x in S).items())) for S in non))
    rep['type_composition_with_cabello'] = dict(Counter(
        str(sorted(Counter(typ(x) for x in S).items())) for S in withc))
    groups = [set(c) - {0} for c in cab]
    rep['cabello_groups_of_three_nonzero_bases'] = [sorted(g) for g in groups]
    rep['non_group_intersection_profile'] = dict(Counter(
        str(sorted(len(set(S) & g) for g in groups)) for S in non))

    # ---------------- (2) Alice-side overlap invariants
    vec = [[rays[i] for i in b] for b in bases]

    def ov(u, v):
        h = I.herm(u, v)
        nu = sum(1 for x in u if x != I.ZERO)
        nv = sum(1 for x in v if x != I.ZERO)
        return Fraction(I.norm2(h), nu * nv)

    OV = {}
    for x in range(22):
        for y in range(22):
            if x != y:
                M = [[ov(vec[x][a], vec[y][b]) for b in range(3)] for a in range(3)]
                OV[(x, y)] = min(tuple(tuple(M[pa[i]][pb[j]] for j in range(3)) for i in range(3))
                                 for pa in itertools.permutations(range(3))
                                 for pb in itertools.permutations(range(3)))

    def sym_pair(x, y):
        a, b = OV[(x, y)], OV[(y, x)]
        return min(a, b)

    def inv_full(T):
        """canonical labelled form of the 5x5 pattern of pair overlap classes,
        minimised over the 120 relabelings of the 5 bases"""
        best = None
        for q in itertools.permutations(T):
            key = tuple(sym_pair(q[i], q[j]) for i in range(len(q)) for j in range(i + 1, len(q)))
            if best is None or key < best:
                best = key
        return best

    def inv_coarse(T):
        return tuple(sorted(sym_pair(x, y) for x, y in itertools.combinations(T, 2)))

    cab_coarse = {inv_coarse(c) for c in cab}
    cab_full = {inv_full(c) for c in cab}
    rep['cabello_coarse_invariants_distinct'] = len(cab_coarse)
    rep['cabello_full_invariants_distinct'] = len(cab_full)
    # all library 5-subsets matching Cabello's overlap pattern
    match5 = []
    for T in itertools.combinations(range(22), 5):
        if inv_coarse(T) in cab_coarse and inv_full(T) in cab_full:
            match5.append(T)
    rep['library_5_subsets_with_cabello_overlap_pattern'] = [list(t) for t in match5]
    hits = []
    for S in non:
        for T in itertools.combinations(S, 5):
            if T in set(match5):
                hits.append([list(S), list(T)])
    rep['non_cabello_6_subsets_containing_cabello_pattern_5_subset'] = hits

    # Bargmann triple invariants for matches that are not Cabello's own sets
    def triples(T):
        vs = [v for x in T for v in vec[x]]
        out = []
        for a, b, c in itertools.combinations(range(len(vs)), 3):
            h1 = I.herm(vs[a], vs[b])
            h2 = I.herm(vs[b], vs[c])
            h3 = I.herm(vs[c], vs[a])
            t = I.zmul(I.zmul(h1, h2), h3)
            n = 1
            for v in (vs[a], vs[b], vs[c]):
                n *= sum(1 for x in v if x != I.ZERO)
            # store real part and |imag| (|imag| makes it antiunitary-invariant)
            z = I.to_c((t,))[0] / n
            out.append((round(z.real, 9), round(abs(z.imag), 9)))
        return sorted(out)
    cab_tr = triples(cab[0])
    rep['bargmann_check_on_extra_matches'] = [
        {'subset': list(T), 'same_triple_multiset_as_cabello': triples(T) == cab_tr}
        for T in match5 if T not in cab]
    json.dump(rep, open(out, 'w'), indent=1)
    print(json.dumps(rep, indent=1))


if __name__ == '__main__':
    main(sys.argv[1])
