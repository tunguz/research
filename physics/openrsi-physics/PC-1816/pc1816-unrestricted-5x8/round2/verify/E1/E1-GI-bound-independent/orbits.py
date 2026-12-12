#!/usr/bin/env python3
"""Independent check of the descriptive claims about word orbits and test sets.
Library group: v -> D P v or D P conj(v), D diagonal sixth roots, P permutation
(432 maps mod global phase).  Stabilizer = maps sending the six Alice bases to
themselves (as sets of lines).  Exact arithmetic (zgeom)."""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zgeom import ZETA_POW, zmul, zconj, parallel, rays_from_exponents

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, '..', '..', '..', 'e57', 'unresolved')


def main():
    d = json.load(open(os.path.join(SRC, 'cert_P435.json')))
    R = rays_from_exponents(d['bases'])
    perms18 = set()
    for perm in itertools.permutations(range(3)):
        for ph in itertools.product(range(6), repeat=3):
            if ph[0] != 0:
                continue          # mod global phase
            for c in (0, 1):
                img = []
                okk = True
                for r in R:
                    w = tuple(zconj(t) for t in r) if c else r
                    v = tuple(zmul(ZETA_POW[ph[i]], w[perm[i]]) for i in range(3))
                    hits = [s for s in range(18) if parallel(v, R[s])]
                    if len(hits) != 1:
                        okk = False
                        break
                    img.append(hits[0])
                if not okk:
                    continue
                # basis structure preserved?
                good = True
                for x in range(6):
                    bs = {img[3 * x + o] // 3 for o in range(3)}
                    if len(bs) != 1:
                        good = False
                        break
                if good:
                    perms18.add(tuple(img))
    perms18 = sorted(perms18)
    words = list(itertools.product(range(3), repeat=6))
    widx = {w: i for i, w in enumerate(words)}

    def act(p, w):
        out = [None] * 6
        for x in range(6):
            s = p[3 * x + w[x]]
            out[s // 3] = s % 3
        return tuple(out)
    orbit_of = {}
    orbits = []
    for w in words:
        if w in orbit_of:
            continue
        orb = sorted({act(p, w) for p in perms18})
        k = len(orbits)
        for u in orb:
            orbit_of[u] = k
        orbits.append(orb)
    sizes = {}
    for o in orbits:
        sizes[len(o)] = sizes.get(len(o), 0) + 1
    reps = {'0': (0, 0, 0, 0, 0, 0), '2': (0, 0, 0, 0, 0, 2), '4': (0, 0, 0, 1, 0, 0),
            '5': (0, 0, 0, 1, 0, 1), '6': (0, 0, 0, 1, 0, 2)}
    rep_orb = {k: orbit_of[v] for k, v in reps.items()}
    res = {'stabilizer_size_ray_perms': len(perms18), 'n_orbits': len(orbits),
           'orbit_size_histogram': sizes,
           'rep_orbit_sizes': {k: len(orbits[rep_orb[k]]) for k in reps}}
    # test sets
    claims = {'cert_P435.json': {'0': 4, '2': 20, '4': 24, '5': 4, '6': 1},
              'cert_I36.json': {'2': 1, '4': 1},
              'cert_I.json': {'2': 1, '4': 1, '6': 1},
              'cert_P42.json': {'0': 1, '2': 5, '4': 6, '5': 1}}
    for f, cl in claims.items():
        dd = json.load(open(os.path.join(SRC, f)))
        ts = [tuple(w) for w in dd['test_set']]
        wt = dd.get('weights', [1] * len(ts))
        expect = {}
        for k, wgt in cl.items():
            for u in orbits[rep_orb[k]]:
                expect[u] = wgt
        got = dict(zip(ts, [int(t) for t in wt]))
        res[f] = {'n': len(ts), 'equals_claimed_orbit_union_with_weights': got == expect,
                  'total_weight': sum(got.values())}
    dd = json.load(open(os.path.join(SRC, 'cert_I41.json')))
    ts = [tuple(w) for w in dd['test_set']]
    res['cert_I41.json'] = {'n': len(ts), 'orbit_counts': {}}
    for u in ts:
        k = str(orbit_of[u])
        res['cert_I41.json']['orbit_counts'][k] = res['cert_I41.json']['orbit_counts'].get(k, 0) + 1
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(HERE, 'res_orbits.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
