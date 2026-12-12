import json, sys, numpy as np, time
from fl_common import *
from scipy.optimize import linprog
from scipy import sparse
S = Setup(); sym = S.symmetries()
files = sys.argv[1:]
Ts = set()
for f in files:
    for r in np.load(f)['packed']:
        Ts.add(bool_to_bits(np.unpackbits(r)[:NW].astype(bool)))
cols = set()
for T in Ts:
    for s in sym:
        cols.add(S.perm_mask(T, s['word_perm']))
Tl = list(cols)
cb = np.array([bits_to_bool(T) for T in Tl])
A = sparse.csr_matrix(cb.T.astype(float))
lp = linprog(np.ones(len(Tl)), A_ub=-A, b_ub=-np.ones(NW), bounds=(0, None), method='highs')
mu = np.maximum(-lp.ineqlin.marginals, 0)
# symmetrize
mus = np.zeros(NW)
for s in sym:
    mus[s['word_perm']] += mu
mus /= len(sym)
print('pool', len(Tl), 'LP', lp.fun, 'sum mu', mu.sum(), 'sym sum', mus.sum(), 'max col weight (sym)', float((cb @ mus).max()))
# orbits
orb = -np.ones(NW, int); reps = []
for w in range(NW):
    if orb[w] >= 0: continue
    o = sorted(set(int(s['word_perm'][w]) for s in sym))
    for x in o: orb[x] = len(reps)
    reps.append((w, len(o)))
supp = sorted(set(orb[np.nonzero(mus > 1e-9)[0]]))
print('support orbits', len(supp), 'support words', int((mus > 1e-9).sum()))
for o in supp:
    w, n = reps[o]
    print('orbit', o, 'rep', w, S.words[w], 'size', n, 'weight/word %.5f' % mus[w], 'orbit total %.4f' % (mus[w] * n))
np.save('gf_mu_sym.npy', mus)
