#!/usr/bin/env python3
"""embed() vs brute force on sparse random graphs (to include negatives). Read-only; prints JSON."""
import itertools, json, os, random, sys
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax')
import embed as EM
CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'
def canon(e):
    u, v = e
    return (u, v) if u < v else (v, u)
sets = [[tuple(map(tuple, e)) for e in C] for C in json.load(open(os.path.join(CERT, 'exact_cegar_X5_state.json')))['cores']]
rng = random.Random(7)
V5 = [(x, i) for x in range(5) for i in range(3)]
cross = [(u, v) for u, v in itertools.combinations(V5, 2) if u[0] != v[0]]
four = [C for C in sets if len({u[0] for e in C for u in e}) == 4]
res = {'agree': 0, 'disagree': 0, 'pos': 0, 'neg': 0}
for C in rng.sample(four, 6):
    parts = sorted({u[0] for e in C for u in e})
    for rep in range(4):
        # graph = image of C minus one edge plus random edges (near-misses give real negatives)
        f = dict(zip(parts, rng.sample(range(5), len(parts))))
        pm = {p: rng.sample(range(3), 3) for p in parts}
        img = [canon(((f[u[0]], pm[u[0]][u[1]]), (f[v[0]], pm[v[0]][v[1]]))) for u, v in C]
        img.pop(rng.randrange(len(img)))
        g = sorted(set(img) | {canon(e) for e in rng.sample(cross, 8)})
        gs = set(g)
        bf = any(all(canon(((dict(zip(parts, fs))[u[0]], dict(zip(parts, ps))[u[0]][u[1]]),
                            (dict(zip(parts, fs))[v[0]], dict(zip(parts, ps))[v[0]][v[1]]))) in gs for u, v in C)
                 for fs in itertools.permutations(range(5), len(parts))
                 for ps in itertools.product(itertools.permutations(range(3)), repeat=len(parts)))
        em = EM.embed(C, g) is not None
        res['pos' if bf else 'neg'] += 1
        res['agree' if bf == em else 'disagree'] += 1
print(json.dumps(res))
