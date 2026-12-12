#!/usr/bin/env python3
"""Residuals of the literals of violated clauses in schema_numeric realizations (tolerance diagnosis)."""
import sys, json, numpy as np
import schema_numeric as SN
import gen
trials, seed = int(sys.argv[1]), int(sys.argv[2])
SN.MODE['distinct'] = '--distinct' in sys.argv
rng = np.random.default_rng(seed)
pool, sec = gen.build(SN.P, None)
names = pool.names
def resid(n, K, Kp, X):
    k = n[0]
    if k == 'e':
        u, v = X[n[1]], X[n[2]]; return abs(u.conj() @ v) / (np.linalg.norm(u) * np.linalg.norm(v))
    if k == 'R':
        u, v = X[n[1]], Kp[n[3]] @ X[n[2]]; return abs(u.conj() @ v) / (np.linalg.norm(u) * np.linalg.norm(v))
    if k == 'P':
        u, v = X[n[1]], Kp[n[3]] @ X[n[2]]; nn = np.linalg.norm(u) * np.linalg.norm(v); return 1 - abs(u.conj() @ v) / nn
    if k == 'E':
        u, v = X[n[1]], K @ X[n[1]]; nn = np.linalg.norm(u) * np.linalg.norm(v); return 1 - abs(u.conj() @ v) / nn
    return None
shown = {}
worst = {}
for t in range(trials):
    K, Kp, X = SN.realization(rng)
    val = SN.semantic(K, Kp, X)
    V = {i + 1: val(n) for i, n in enumerate(names)}
    for s in ('trans', 'chain', 'chaineig', 'eigR', 'eigP'):
        for c in sec[s]:
            lv = [(V[abs(l)] if l > 0 else not V[abs(l)]) for l in c]
            if not any(lv):
                r = [(('+' if l > 0 else '-') + str(names[abs(l) - 1]), float('%.3g' % resid(names[abs(l) - 1], K, Kp, X))) for l in c]
                concl = max(rr for (nm, rr), l in zip(r, c) if l > 0)
                prem = max(rr for (nm, rr), l in zip(r, c) if l < 0)
                worst[s] = max(worst.get(s, 0), min(rr for (nm, rr), l in zip(r, c) if l > 0))
                if shown.get(s, 0) < 2:
                    shown[s] = shown.get(s, 0) + 1
                    print(t, s, r, 'eigvals', np.round(np.linalg.eigvalsh(K), 4))
print('max over violations of the smallest conclusion residual:', worst)
