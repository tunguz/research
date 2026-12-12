#!/usr/bin/env python3
"""Independent check of the descriptive claims about word orbits:
stabilizer of the configuration inside the 432-element library group
(permutation matrices x sixth-root diagonal phases mod global phase, x complex
conjugation), induced action on the 729 words, orbit sizes, and whether the
E1 test sets are the claimed unions of orbits with orbit-constant weights."""
import itertools
import json
import os

import numpy as np

D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
OUT = os.path.dirname(os.path.abspath(__file__))
zeta = np.exp(1j * np.pi / 3)


def main():
    d = json.load(open(os.path.join(D, 'cert_P435.json')))
    rays = [np.array([zeta ** k for k in r]) / np.sqrt(3) for B in d['bases'] for r in B]
    lab = [(x, o) for x in range(6) for o in range(3)]

    def find(v):
        for s, a in enumerate(rays):
            if abs(abs(np.vdot(a, v)) - 1) < 1e-9:
                return s
        return None
    elems = []
    for perm in itertools.permutations(range(3)):
        P = np.eye(3)[list(perm)]
        for ph in itertools.product(range(6), repeat=2):
            Dg = np.diag([1, zeta ** ph[0], zeta ** ph[1]])
            for conj in (False, True):
                img = []
                for a in rays:
                    v = Dg @ P @ (np.conj(a) if conj else a)
                    s = find(v)
                    if s is None:
                        break
                    img.append(s)
                if len(img) == 18 and len(set(img)) == 18:
                    # induced map on labels must send bases to bases
                    bmap = {}
                    good = True
                    for s, t in enumerate(img):
                        x, o = lab[s]
                        x2, o2 = lab[t]
                        if bmap.setdefault(x, x2) != x2:
                            good = False
                    if good:
                        elems.append(tuple(img))
    elems = sorted(set(elems))
    words = list(itertools.product(range(3), repeat=6))
    widx = {w: i for i, w in enumerate(words)}

    def act(img, w):
        out = [None] * 6
        for x in range(6):
            x2, o2 = lab[img[3 * x + w[x]]]
            out[x2] = o2
        return tuple(out)
    perms = [[widx[act(g, w)] for w in words] for g in elems]
    orb = [-1] * len(words)
    orbits = []
    for i in range(len(words)):
        if orb[i] >= 0:
            continue
        o = sorted(set(p[i] for p in perms))
        for j in o:
            orb[j] = len(orbits)
        orbits.append(o)
    sizes = {}
    for o in orbits:
        sizes[len(o)] = sizes.get(len(o), 0) + 1
    rep = lambda o: words[o[0]]
    res = {'stabilizer_size': len(elems), 'n_orbits': len(orbits), 'orbit_size_hist': sizes}
    named = {}
    for w in [(0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 2), (0, 0, 0, 1, 0, 0), (0, 0, 0, 1, 0, 1), (0, 0, 0, 1, 0, 2)]:
        named[str(w)] = orb[widx[w]]
    res['orbit_of'] = named
    for f in ['cert_P435.json', 'cert_P42.json', 'cert_I41.json', 'cert_I36.json', 'cert_I.json']:
        dd = json.load(open(os.path.join(D, f)))
        S = [tuple(w) for w in dd['test_set']]
        wts = [int(x) for x in dd.get('weights', [1] * len(S))]
        byorb = {}
        for w, x in zip(S, wts):
            byorb.setdefault(orb[widx[w]], []).append(x)
        info = {}
        for k, xs in sorted(byorb.items()):
            info[k] = {'rep': rep(orbits[k]), 'orbit_size': len(orbits[k]), 'n_in_test': len(xs),
                       'weights': sorted(set(xs))}
        res[f] = {'orbits': info, 'full_orbits_only': all(v['n_in_test'] == v['orbit_size'] for v in info.values()),
                  'weight_constant_per_orbit': all(len(v['weights']) == 1 for v in info.values())}
        print(f, res[f])
    print({k: res[k] for k in ('stabilizer_size', 'n_orbits', 'orbit_size_hist', 'orbit_of')})
    json.dump(res, open(os.path.join(OUT, 'orbits_check.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
