#!/usr/bin/env python3
"""Independent count of E57 seven-basis orbits (verifier N6-logic).

Group: x -> P diag(1, z2, z3) x or P diag(1, z2, z3) conj(x), P a coordinate
permutation, z2, z3 twelfth roots of unity, kept if it maps the 57 E57 rays
(search/library_sweep.py order) onto themselves.  The induced permutations of
the 22 bases form a group H.  Burnside: #orbits of 7-subsets =
(1/|H|) sum_h fix(h), fix(h) = [x^7] prod_cycles (1 + x^len).
Also checks that the 644 job representatives are pairwise inequivalent
(distinct canonical forms) and that their number equals the Burnside count.
Output: orbit_count.json
"""
import itertools
import json
import os
import sys

ANY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
sys.path.insert(0, ANY)
import numpy as np  # noqa: E402
import core  # noqa: E402


def main():
    rays, bases = core.library('e57')
    R = np.array(rays)
    n = len(rays)
    z = [np.exp(2j * np.pi * k / 12) for k in range(12)]
    bset = {frozenset(b): i for i, b in enumerate(bases)}
    perms = set()
    for P in itertools.permutations(range(3)):
        Pm = np.eye(3)[list(P)]
        for a in range(12):
            for b in range(12):
                U = Pm @ np.diag([1, z[a], z[b]])
                for cj in (False, True):
                    img = (U @ (R.conj() if cj else R).T).T
                    ov = np.abs(img.conj() @ R.T)
                    ok = np.all(np.sum(np.abs(ov - 1) < 1e-8, axis=1) == 1)
                    if not ok:
                        continue
                    rmap = np.argmax(np.abs(ov - 1) < 1e-8, axis=1)
                    bp = []
                    for bb in bases:
                        key = frozenset(int(rmap[i]) for i in bb)
                        if key not in bset:
                            ok = False
                            break
                        bp.append(bset[key])
                    if ok:
                        perms.add(tuple(bp))
    H = sorted(perms)
    nb = len(bases)

    def fix7(p):
        seen = [False] * nb
        poly = [1] + [0] * 7
        for s in range(nb):
            if seen[s]:
                continue
            L = 0
            t = s
            while not seen[t]:
                seen[t] = True
                t = p[t]
                L += 1
            new = poly[:]
            for k in range(7 - L + 1):
                new[k + L] += poly[k]
            poly = new
        return poly[7]
    tot = sum(fix7(p) for p in H)
    assert tot % len(H) == 0
    burnside = tot // len(H)
    jobs = [tuple(j['idx']) for j in json.load(open(os.path.join(ANY, 'results', 'jobs_e57_seven.json')))]

    def canon(S):
        return min(tuple(sorted(p[i] for i in S)) for p in H)
    can = [canon(S) for S in jobs]
    out = {'n_rays': n, 'n_bases': nb, 'group_order_on_bases': len(H), 'n_7subsets': sum(1 for _ in itertools.combinations(range(nb), 7)),
           'burnside_orbits': burnside, 'n_jobs': len(jobs), 'jobs_distinct_orbits': len(set(can)),
           'jobs_complete_and_irredundant': len(set(can)) == len(jobs) == burnside}
    print(json.dumps(out))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'orbit_count.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
