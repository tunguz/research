"""Explicit check of the integer cover found by closed_sets.py: build each POVM from its generators,
check PSD, sum = I, and exclusion of every claimed word by direct probability evaluation
P(a,b) = a^dag B_b a (= 3 x joint prob at the max. ent. state, up to conj convention).
Also inspect the LP dual: support, pairwise co-excludability of the support words (SDP/LP).
"""
import json, itertools
import numpy as np, cvxpy as cp
from scipy.optimize import linprog
import closed_sets as CS
from mub_common import WORDS, RAYS, PLANES

d = json.load(open('closed_sets.json'))
cols = [int(c) for c in d['int_cols']]
print('integer cover size', len(cols), 'sizes', d['int_col_sizes'])
cov = 0
allok = True
povms = []
for c in cols:
    E = CS.E_of(c)
    Ls = [CS.GENS[g][1] for g in E if CS.GENS[g][0] == 'L']
    Ps = [CS.GENS[g][1] for g in E if CS.GENS[g][0] == 'P']
    elems = []
    if not Ps:
        A = np.array([CS.herm_vec(np.outer(v, v.conj())) for v in Ls]).T
        r = linprog(np.zeros(len(Ls)), A_eq=A, b_eq=CS.herm_vec(np.eye(3)), bounds=[(0, None)] * len(Ls), method='highs')
        elems = [r.x[k] * np.outer(v, v.conj()) for k, v in enumerate(Ls) if r.x[k] > 1e-12]
    else:
        ys = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
        cs = cp.Variable(len(Ls), nonneg=True) if Ls else None
        acc = sum(PLANES[x][i] @ Y @ PLANES[x][i].conj().T for Y, (x, i) in zip(ys, Ps))
        if Ls:
            acc = acc + sum(cs[k] * np.outer(v, v.conj()) for k, v in enumerate(Ls))
        cp.Problem(cp.Minimize(0), [acc == np.eye(3)] + [Y >> 0 for Y in ys]).solve(solver=cp.CLARABEL)
        elems = [PLANES[x][i] @ Y.value @ PLANES[x][i].conj().T for Y, (x, i) in zip(ys, Ps)]
        if Ls:
            elems += [cs.value[k] * np.outer(v, v.conj()) for k, v in enumerate(Ls) if cs.value[k] > 1e-12]
    S = sum(elems)
    psd = min(np.linalg.eigvalsh((B + B.conj().T) / 2).min() for B in elems)
    err = np.abs(S - np.eye(3)).max()
    words = [k for k in range(81) if (c >> k) & 1]
    worst = 0
    for k in words:
        w = WORDS[k]
        for B in elems:
            m = min(abs(np.vdot(RAYS[x][w[x]], B @ RAYS[x][w[x]])) for x in range(4))
            worst = max(worst, m)
    ok = err < 1e-8 and psd > -1e-10 and worst < 1e-9
    allok &= ok
    cov |= c
    povms.append({'n_elems': len(elems), 'ranks': [int(np.sum(np.linalg.eigvalsh(B) > 1e-9)) for B in elems],
                  'sum_err': err, 'min_eig': psd, 'max_excl_prob': worst, 'words': [''.join(map(str, WORDS[k])) for k in words]})
    print('POVM: %d elems ranks %s | sum err %.1e min eig %.1e | %d words, max min-prob %.1e' %
          (len(elems), povms[-1]['ranks'], err, psd, len(words), worst))
print('all POVMs valid & excluding:', allok, '| union covers all 81:', cov == (1 << 81) - 1)
dual = np.array(d['dual'])
sup = [k for k in range(81) if dual[k] > 1e-7]
print('LP value', d['frac_cover'], 'dual sum', dual.sum(), 'support size', len(sup))
print('dual support', [(''.join(map(str, WORDS[k])), round(dual[k], 6)) for k in sup])
# max weight of a maximal column under the dual
mx = max(sum(dual[k] for k in range(81) if (int(M) >> k) & 1) for M in d['maximal_columns'])
print('max column weight under dual', mx)
# pairwise co-excludability among dual support words
pairs = []
for a, b in itertools.combinations(sup, 2):
    T = (1 << a) | (1 << b)
    E = CS.E_of(T)
    f = CS.feasible(E)
    pairs.append((a, b, f[0], f[1], f[2]))
print('co-excludable pairs within support:', sum(p[2] for p in pairs), 'of', len(pairs))
json.dump({'povms': povms, 'all_ok': bool(allok), 'covers_all': cov == (1 << 81) - 1, 'dual_support': [''.join(map(str, WORDS[k])) for k in sup],
           'dual_vals': [dual[k] for k in sup], 'max_col_weight': mx,
           'support_pairs': [(''.join(map(str, WORDS[a])), ''.join(map(str, WORDS[b])), bool(f), h, (None if v is None else float(v))) for a, b, f, h, v in pairs]},
          open('verify_cover.json', 'w'), indent=1)
