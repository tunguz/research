#!/usr/bin/env python3
"""Which of B2's 25 exact cores are relabellings of B1's 27 blocked sets (informational for 'independent')."""
import itertools, json, os
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
st = json.load(open(os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json')))['cores']
xs = json.load(open(os.path.join(ROOT, 'attack/exact/certify/exact_cegar_X4_state.json')))['cores']
b2 = json.load(open(os.path.join(ROOT, 'attack/exact/cegar4x11/state_fresh.json')))['cores']
summ = json.load(open(os.path.join(ROOT, 'attack/exact/certify/summary.json')))['P4']['rows']
meth = {r['core']: r['method'] for r in summ}
sel = [k for k in range(len(st)) if os.path.exists(os.path.join(ROOT, f'attack/exact/certify/certificates/P4_core{k:03d}.json'))]
def key(C):
    return frozenset(frozenset((tuple(u), tuple(v))) for u, v in C)
def orbit(C, P=4):
    out = set()
    C = [(tuple(u), tuple(v)) for u, v in C]
    for sig in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            out.add(frozenset(frozenset(((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]]))) for u, v in C))
    return out
b1 = [(f'P4_{k}', st[k], meth.get(k)) for k in sel] + [('X4_0', xs[0], 'algebraic'), ('X4_1', xs[1], 'combinatorial')]
orbs = [(n, orbit(C), m) for n, C, m in b1]
res = []
for j, C in enumerate(b2):
    kC = key(C)
    hits = [(n, m) for n, o, m in orbs if kC in o]
    # also: is some B1 set a SUBSET of an image of this B2 core, or vice versa (subsumption)?
    res.append({'b2_core': j, 'edges': len(C), 'same_orbit_as_b1': hits})
out = {'rows': res, 'n_b2_equal_to_some_b1_set': sum(1 for r in res if r['same_orbit_as_b1'])}
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'overlap_b1_b2.json'), 'w'), indent=1)
print(json.dumps([r for r in res if r['same_orbit_as_b1']]), out['n_b2_equal_to_some_b1_set'])
