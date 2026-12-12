#!/usr/bin/env python3
"""Independent bookkeeping for claim C2: rebuild the 432-element symmetry
group of the E57 bases from scratch (monomial maps with 6th-root phases,
coordinate permutations, optional complex conjugation; each checked exactly
to map E57 rays to E57 rays), compute canonical forms (lexicographically
smallest sorted image) and check that the 97 certified configurations are
97 distinct orbits, all among the 143 orbits reported alive at G = I, plus
the W-flag breakdown (10 / 2 / 85) and the all-unimodular orbits.
Also recounts all 644 orbits (canonical forms of all C(22,7) subsets)."""
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify_c2 import build_e57, mul, cj, iszero  # noqa: E402

SEVEN = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven'
REPS = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors/results/e57_seven_reps.json'
UNITS = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]


def key(v):
    u = next(t for t in v if not iszero(t))
    return tuple(mul(cj(u), t) for t in v)


def main():
    rays, bases = build_e57()
    rkey = {key(r): i for i, r in enumerate(rays)}
    bidx = {b: i for i, b in enumerate(bases)}
    perms_r, perms_b = set(), []
    for P in itertools.permutations(range(3)):
        for z1 in UNITS:
            for z2 in UNITS:
                D = [(1, 0), z1, z2]
                for conj in (False, True):
                    img = []
                    for r in rays:
                        v = [mul(D[m], r[P[m]]) for m in range(3)]
                        if conj:
                            v = [cj(t) for t in v]
                        img.append(rkey[key(v)])          # KeyError if not a symmetry
                    t = tuple(img)
                    if t in perms_r:
                        continue
                    perms_r.add(t)
                    pb = []
                    for b in bases:
                        pb.append(bidx[tuple(sorted(img[i] for i in b))])
                    perms_b.append(tuple(pb))
    G = len(perms_b)
    distinct_on_bases = len(set(perms_b))

    def canon(s):
        return min(tuple(sorted(p[i] for i in s)) for p in perms_b)

    # all 644 orbits
    import numpy as np
    PB = np.array(perms_b, dtype=np.int64)
    combos = np.array(list(itertools.combinations(range(len(bases)), 7)), dtype=np.int64)
    allcanon = set()
    for st in range(0, len(combos), 4000):
        C = combos[st:st + 4000]
        img = np.sort(PB[:, C], axis=2)
        k = np.zeros(img.shape[:2], dtype=np.int64)
        for j in range(7):
            k = k * 32 + img[:, :, j]
        best = img[np.argmin(k, axis=0), np.arange(len(C))]
        allcanon.update(tuple(int(t) for t in row) for row in best)
    reps = [tuple(r) for r in json.load(open(REPS))['reps']]
    res = json.load(open(os.path.join(SEVEN, 'results.json')))
    alive = [tuple(x) for x in res['W_larger_than_I3']] + [tuple(x) for x in res['W_equal_I3']] + \
        [tuple(x[0]) for x in res['W_ambiguous_1e-5']]
    cert = [tuple(x) for x in res['anystate_exact_7x6_excluded']['configs']]
    ver = json.load(open(os.path.join(HERE, 'verify_all.json')))
    myver = sorted(set(tuple(r['idx']) for r in ver['records'] if r.get('ok')))
    orbits7 = [json.loads(l) for l in open(os.path.join(SEVEN, 'results', 'orbits7.jsonl')) if l.strip()]
    alive7 = sorted(tuple(o['idx']) for o in orbits7 if o['verdict'] != 'dead-exact')
    any7 = sorted(tuple(o['idx']) for o in orbits7 if o.get('anystate_exact'))

    def unimod(s):
        return all(all(not iszero(t) for t in rays[i]) for b in s for i in bases[b])
    out = {
        'group_order_on_rays': G, 'distinct_on_bases': distinct_on_bases,
        'orbits_all_7subsets': len(allcanon), 'reps_file_equals_my_canonical_set': set(reps) == allcanon,
        'alive_listed': len(alive), 'alive_distinct': len(set(alive)),
        'alive_distinct_orbits': len(set(canon(s) for s in alive)),
        'alive_lists_match_orbits7': sorted(set(alive)) == alive7,
        'certified_in_results_json': len(cert), 'my_verified': len(myver),
        'results_json_certified_equals_my_verified': sorted(set(cert)) == myver,
        'orbits7_anystate_equals_my_verified': any7 == myver,
        'my_verified_distinct_orbits': len(set(canon(s) for s in myver)),
        'my_verified_are_canonical': all(canon(s) == s for s in myver),
        'my_verified_subset_of_alive': set(myver) <= set(alive),
        'breakdown': {
            'W=I/3': [len([s for s in myver if s in set(map(tuple, res['W_equal_I3']))]), len(res['W_equal_I3'])],
            'ambiguous': [len([s for s in myver if s in set(tuple(x[0]) for x in res['W_ambiguous_1e-5'])]),
                          len(res['W_ambiguous_1e-5'])],
            'W>I/3': [len([s for s in myver if s in set(map(tuple, res['W_larger_than_I3']))]),
                      len(res['W_larger_than_I3'])]},
        'all_unimodular_alive': [s for s in sorted(set(alive)) if unimod(s)],
        'all_unimodular_alive_certified': [s for s in sorted(set(alive)) if unimod(s) and s in set(myver)],
        'all_unimodular_orbits_all644': len([s for s in allcanon if unimod(s)]),
    }
    json.dump(out, open(os.path.join(HERE, 'orbits_bookkeeping.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
