import json, numpy as np
from fl_common import *
S = Setup(); sym = S.symmetries()
recs = [json.loads(l) for l in open('w_map.jsonl')]
def G_of(r): return np.array([[complex(*z) for z in row] for row in r['G']])
def enc(G): return [[[float(z.real), float(z.imag)] for z in row] for row in np.asarray(G, dtype=complex)]
# cluster representatives (same order as w_analyze)
reps = []
for r in recs:
    G = G_of(r); hit = False
    for rep in reps:
        if any(np.linalg.norm(S.act_G(s, G) - rep['G']) < 2e-5 for s in sym):
            rep['n'] += 1; hit = True; break
    if not hit: reps.append({'G': G, 'n': 1})
reps.sort(key=lambda r: -r['n'])
pts = []
def add(label, G, kind):
    G = np.asarray(G, dtype=complex); G = (G + G.conj().T) / 2; G = G / np.trace(G).real
    pts.append({'label': label, 'G': enc(G), 'kind': kind})
I3 = np.eye(3) / 3
add('d334', np.diag([.3, .3, .4]), 'symmetric extreme (stab 72)')
for g in (0.308333333333, 0.316666666667, 0.325):
    add('seg%.4f' % g, np.diag([g, g, 1 - 2 * g]), 'symmetric segment (stab 72)')
z0 = -(np.sqrt(21) - 3) / 20
X0 = np.array([[0.3, z0, 0], [z0, 0.3, 0], [0, 0, 0.4]])
add('X0', X0, 'extreme stab 24, snapped exact z=-(sqrt21-3)/20')
z8 = (2 * np.sqrt(3) - 3) / 10
X8 = np.array([[0.3, z8, 0], [z8, 0.3, 0], [0, 0, 0.4]])
add('X8', X8, 'extreme stab 24, snapped exact z=(2sqrt3-3)/10')
X10 = np.diag([4, 3, 4]) / 11
add('X10', X10, 'extreme stab 36, snapped diag(4,3,4)/11')
for i in (1, 6, 14, 2, 3, 4, 5, 30, 20, 22, 23, 9, 13):
    add('R%d' % i, reps[i]['G'], 'W boundary maximiser #%d (numerical)' % i)
for nm, X in (('X0', X0), ('X8', X8), ('X10', X10), ('d334', np.diag([.3, .3, .4])), ('R1', reps[1]['G']), ('R2', reps[2]['G']), ('R6', reps[6]['G'])):
    add('mid_' + nm, (I3 + X) / 2, 'midpoint I/3 -- %s' % nm)
rng = np.random.default_rng(7)
allext = [rep['G'] for rep in reps]
for k in range(6):
    idx = rng.choice(len(allext), size=4, replace=False)
    lam = rng.dirichlet(np.ones(5))
    Gs = [S.act_G(sym[rng.integers(72)], allext[i]) for i in idx]
    G = lam[0] * I3 + sum(l * g for l, g in zip(lam[1:], Gs))
    add('rnd%d' % k, G, 'random convex combination of I/3 and 4 boundary points')
json.dump(pts, open('pts_landscape.json', 'w'), indent=0)
print(len(pts), [p['label'] for p in pts])
