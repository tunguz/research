import json, numpy as np
from fl_common import *
S = Setup(); sym = S.symmetries()
recs = [json.loads(l) for l in open('w_map.jsonl')]
print('records', len(recs), 'all verified', all(r['verified'] for r in recs))
def G_of(r): return np.array([[complex(*z) for z in row] for row in r['G']])
pts = [G_of(r) for r in recs]
# cluster maximizers up to symmetry
reps = []
for r, G in zip(recs, pts):
    found = False
    for rep in reps:
        for s in sym:
            if np.linalg.norm(S.act_G(s, G) - rep['G']) < 2e-5:
                rep['n'] += 1; found = True; break
        if found: break
    if not found:
        reps.append({'G': G, 'n': 1, 'eig': np.linalg.eigvalsh(G), 'stab': len(S.stabilizer(G, 1e-6))})
print('distinct maximizers up to symmetry:', len(reps))
for i, rep in enumerate(sorted(reps, key=lambda r: -r['n'])):
    G = rep['G']
    print(i, 'hits', rep['n'], 'eig', np.round(rep['eig'], 5), 'stab', rep['stab'], 'dist', round(float(np.linalg.norm(G - np.eye(3)/3)), 5),
          'G33', round(G[2,2].real, 5), 'diag', np.round(np.diag(G).real, 5), 'offd', np.round([G[0,1], G[0,2], G[1,2]], 5))
# max distance and eigenvalue range among verified maximizers
ev = np.array([r['eig'] for r in recs])
print('eig range: min', ev[:,0].min(), 'max', ev[:,2].max(), 'max dist', max(r['dist_I3'] for r in recs))
