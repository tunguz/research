"""Independent numerical cross-check (cvxpy + Clarabel through povm_check.Cone,
not core.py's direct SOCP):
 (a) every pair of the 41 clique words is NOT jointly excludable by one Bob
     POVM at G = I;
 (b) every one of the 729 words IS excludable at G = I (so I/3 is in W)."""
import json, time, itertools, warnings
warnings.filterwarnings('ignore')
import numpy as np
import core
import povm_check as PC
eng = core.Engine()
cone = PC.Cone(eng.C, None)
cl = json.load(open('clique.json'))['clique']
t = time.time()
bad = []
for w1, w2 in itertools.combinations(cl, 2):
    E = 0
    for g, m in enumerate(cone.masks):
        if (m >> w1) & 1 and (m >> w2) & 1:
            E |= 1 << g
    if cone.feasible(E):
        bad.append((w1, w2))
print('(a) clique pairs tested %d, jointly excludable (should be 0): %d  %.0fs' % (len(cl) * (len(cl) - 1) // 2, len(bad), time.time() - t), flush=True)
nfeas = 0
for w in range(eng.nb):
    E = 0
    for g, m in enumerate(cone.masks):
        if (m >> w) & 1:
            E |= 1 << g
    nfeas += bool(cone.feasible(E))
print('(b) words excludable at G = I: %d of %d  %.0fs' % (nfeas, eng.nb, time.time() - t), flush=True)
json.dump({'clique_pairs_jointly_excludable': bad, 'words_excludable_at_I': nfeas, 'words': eng.nb},
          open('xcheck_clique.json', 'w'))
