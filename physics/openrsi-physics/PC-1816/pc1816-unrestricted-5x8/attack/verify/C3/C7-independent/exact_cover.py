"""Exact check of the explicit 7-setting cover claimed in C7 (own code, exact Z[w] arithmetic)."""
import json, itertools, collections, sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
import zw
from zw import *

out = {}
check_config()
lines, S = special_lines()
out['n_rays'] = NRAY
out['n_special_lines'] = len(lines)
out['S_size_hist'] = dict(collections.Counter(len(s) for s in S))
print('rays', NRAY, 'special lines', len(lines), 'S-size hist', out['S_size_hist'])

def outer(u):
    return [[mul(u[i], conj(u[j])) for j in range(3)] for i in range(3)]

# ---- POVM A: {(2/3) v_k v_k^dag, e3 e3^dag}, v_k = (1,-w^k,0)/sqrt2 -> weights 1/3 on u_k=(1,-w^k,0)
us = [(ONE, neg(pw(W, k)), ZERO) for k in range(3)]
e3 = (ZERO, ZERO, ONE)
tot = [[ZERO] * 3 for _ in range(3)]
for u in us:
    o = outer(u)
    for i in range(3):
        for j in range(3):
            tot[i][j] = add(tot[i][j], o[i][j])
o = outer(e3)
for i in range(3):
    for j in range(3):
        tot[i][j] = add(tot[i][j], mul((3, 0), o[i][j]))
povmA_ok = all(tot[i][j] == ((3, 0) if i == j else ZERO) for i in range(3) for j in range(3))
print('POVM A sums to identity exactly (3*sum == 3I):', povmA_ok)
SA = [frozenset(r for r in range(NRAY) if iszero(herm(RAYS[r], v))) for v in us + [e3]]
print('S-sets of POVM A elements:', [[RAYLAB[r] for r in sorted(s)] for s in SA])
mA = excluded_mask(SA)
nA = int(mA.sum())
# description check: std answer in {0,1} (e1,e2) and six copy answers cover Z3
desc = np.array([(w[0] in (0, 1)) and len(set(w[1:].tolist())) == 3 for w in WORDS])
print('POVM A excludes', nA, 'words; matches description set:', bool((desc == mA).all()),
      '; formula 2*(3^6-3*2^6+3) =', 2 * (3 ** 6 - 3 * 2 ** 6 + 3))
out['povmA'] = {'sum_identity_exact': povmA_ok, 'n_excluded': nA,
                'matches_description': bool((desc == mA).all())}

# ---- all orthonormal bases among special lines (exact orthogonality)
nl = len(lines)
orth = [[iszero(herm(lines[p], lines[q])) for q in range(nl)] for p in range(nl)]
bases = []
for p in range(nl):
    for q in range(p + 1, nl):
        if not orth[p][q]:
            continue
        for r in range(q + 1, nl):
            if orth[p][r] and orth[q][r]:
                bases.append((p, q, r))
print('orthonormal bases from special lines:', len(bases))
bmask = [excluded_mask([S[p], S[q], S[r]]) for (p, q, r) in bases]
bsz = [int(m.sum()) for m in bmask]
out['n_bases'] = len(bases)
out['basis_size_hist'] = dict(collections.Counter(bsz))
print('basis excluded-size histogram:', out['basis_size_hist'])

# ---- cover: POVM A + k bases covering all words (MILP over bases; exact check afterwards)
rest = ~mA
idx = [i for i in range(len(bases)) if bsz[i] > 0]
A = np.array([bmask[i][rest] for i in idx], dtype=float).T  # words x bases
c = np.ones(len(idx))
res = milp(c, constraints=[LinearConstraint(A, lb=np.ones(A.shape[0]), ub=np.inf)],
           integrality=np.ones(len(idx)), bounds=Bounds(0, 1), options={'time_limit': 300})
sel = [idx[i] for i in range(len(idx)) if res.x[i] > 0.5]
print('min number of extra bases after POVM A (MILP over basis columns):', len(sel), res.status, res.message)
union = mA.copy()
for i in sel:
    union |= bmask[i]
cover_ok = bool(union.all())
print('union covers all', NW, 'words:', cover_ok, '; sizes', [nA] + [bsz[i] for i in sel])
out['cover'] = {'n_bob_settings': 1 + len(sel), 'covers_all': cover_ok, 'sizes': [nA] + [bsz[i] for i in sel],
                'bases': [[[str(lines[k][t]) for t in range(3)] for k in bases[i]] for i in sel],
                'bases_S': [[[RAYLAB[r] for r in sorted(S[k])] for k in bases[i]] for i in sel]}
# best without POVM A, only bases (for context)
A2 = np.array([bmask[i] for i in idx], dtype=float).T
res2 = milp(np.ones(len(idx)), constraints=[LinearConstraint(A2, lb=np.ones(NW), ub=np.inf)],
            integrality=np.ones(len(idx)), bounds=Bounds(0, 1), options={'time_limit': 300})
print('min cover using projective special-line bases only:', int(round(res2.fun)) if res2.x is not None else None, res2.message)
out['min_cover_bases_only'] = int(round(res2.fun)) if res2.x is not None else None
json.dump(out, open('exact_cover.json', 'w'), indent=1, default=str)
# save lines for reuse
json.dump({'lines': [[list(c) for c in v] for v in lines], 'S': [sorted(s) for s in S]},
          open('lines.json', 'w'))
