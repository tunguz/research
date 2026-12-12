#!/usr/bin/env python3
"""Relations between the X4 sets and the saved 4x11 cores (relabelling orbits / subgraph images)."""
import itertools
import json

NONMAX = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax'
CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'


def canon(e):
    u, v = e
    return (u, v) if u < v else (v, u)


def images(C, P=4):
    parts = sorted({u[0] for e in C for u in e})
    out = set()
    for f in itertools.permutations(range(P), len(parts)):
        fm = dict(zip(parts, f))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=len(parts)):
            pm = dict(zip(parts, perms))
            out.add(frozenset(canon(((fm[u[0]], pm[u[0]][u[1]]), (fm[v[0]], pm[v[0]][v[1]]))) for u, v in C))
    return out


def T(C):
    return [canon((tuple(u), tuple(v))) for u, v in C]


cores = [T(C) for C in json.load(open(NONMAX + '/results/cegar_P4B11_state.json'))['cores']]
x4 = [T(C) for C in json.load(open(CERT + '/exact_cegar_X4_state.json'))['cores']]
res = {}
for xi, X in enumerate(x4):
    Xs = frozenset(X)
    same_orbit = [k for k, C in enumerate(cores) if len(C) == len(X) and Xs in images(C)]
    contains = [k for k, C in enumerate(cores) if any(img <= Xs for img in images(C))]
    contained_in = [k for k, C in enumerate(cores) if any(img <= frozenset(C) for img in images(X))]
    res[f'X4_core{xi:03d}'] = {'edges': len(X), 'settings': len({u[0] for e in X for u in e}),
                               'same_orbit_as_saved': same_orbit, 'contains_image_of_saved': contains,
                               'is_contained_in_image_of_saved': contained_in}
# the 7 edges actually used by the combinatorial certificate of X4_core001
c1 = json.load(open(CERT + '/certificates/X4_core001.json'))
used = sorted({canon((tuple(f['a']), tuple(f['b']))) for f in c1['facts'] if f['rule'] == 'edge'})
res['X4_core001_edges_used_by_certificate'] = [list(map(list, e)) for e in used]
res['X4_core001_used_settings'] = sorted({u[0] for e in used for u in e})
U = frozenset(used)
res['saved_cores_containing_image_of_used7'] = [k for k, C in enumerate(cores) if any(img <= frozenset(C) for img in images(used))]
res['used7_contains_image_of_saved'] = [k for k, C in enumerate(cores) if any(img <= U for img in images(C))]
print(json.dumps(res, indent=1))
