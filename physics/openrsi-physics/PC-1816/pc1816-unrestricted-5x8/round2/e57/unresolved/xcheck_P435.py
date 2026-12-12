"""Independent numerical cross-check (cvxpy + Clarabel via povm_check.Cone):
every pair listed in cert_P435.json and every inclusion-minimal clique of
weight > U of the remaining pairs is NOT excludable by one Bob POVM at G = I.
Orbit representatives under the 36 word permutations are tested."""
import json, time, itertools, warnings
warnings.filterwarnings('ignore')
import numpy as np
import core
import povm_check as PC
eng = core.Engine()
cone = PC.Cone(eng.C, None)
d = json.load(open('cert_P435.json'))
widx = {tuple(w): i for i, w in enumerate(eng.C.words)}
S = [widx[tuple(w)] for w in d['test_set']]
wts, U = d['weights'], d['U']
listed = set(map(tuple, d['incompatible_pairs']))
n = len(S)
comp = [0] * n
for i in range(n):
    for j in range(n):
        if i != j and (min(i, j), max(i, j)) not in listed:
            comp[i] |= 1 << j
heavy = []
def rec(C, ws, mw, P):
    while P:
        low = P & -P; v = low.bit_length() - 1; P ^= low
        w2, m2 = ws + wts[v], min(mw, wts[v])
        if w2 > U:
            if w2 - m2 <= U:
                heavy.append(C + [v])
            continue
        rec(C + [v], w2, m2, P & comp[v])
rec([], 0, 10 ** 9, (1 << n) - 1)
sets = [[S[i], S[j]] for i, j in listed] + [[S[i] for i in K] for K in heavy]
reps = {}
for s in sets:
    m = sum(1 << w for w in s)
    key = min(eng.apply_wperm(m, p) for p in eng.wperms)
    reps.setdefault(key, m)
t = time.time()
nfeas = 0
for m in reps.values():
    E = 0
    for g, gm in enumerate(cone.masks):
        if (m & ~gm) == 0:
            E |= 1 << g
    nfeas += bool(cone.feasible(E))
print('sets claimed infeasible: %d (%d pairs, %d heavy cliques), orbit representatives %d, found feasible by cvxpy: %d  %.0fs'
      % (len(sets), len(listed), len(heavy), len(reps), nfeas, time.time() - t), flush=True)
json.dump({'sets': len(sets), 'pairs': len(listed), 'heavy': len(heavy), 'reps': len(reps), 'feasible_found': nfeas},
          open('xcheck_P435.json', 'w'))
