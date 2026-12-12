"""126-word sub-problem (orbits 0,2,4,5,6 of the 36-element group), own code.
(a) dual side: weights 4/20/24/4/1 -> enumerate every pairwise-compatible set that first exceeds
    weight 24 (DFS in index order over MY pair graph) and test each with MY oracle;
(b) primal side: re-verify the 297 columns of cg_sub_02456.json with my oracle, re-solve the
    covering LP (HiGHS) and an own column generation (exact closure-based pricing restricted
    to the columns found + their images is not complete; see log)."""
import json, time, numpy as np
from scipy.optimize import linprog
import e1lib as L
t0 = time.time()
perms = json.load(open('sym_perms.json'))['perms']
orb, orbits = L.word_orbits(perms)
reps = {k: L.WORDS[o[0]] for k, o in enumerate(orbits)}
assert reps[0] == (0,) * 6 and reps[2] == (0, 0, 0, 0, 0, 2) and reps[4] == (0, 0, 0, 1, 0, 0)
assert reps[5] == (0, 0, 0, 1, 0, 1) and reps[6] == (0, 0, 0, 1, 0, 2)
WT = {0: 4, 2: 20, 4: 24, 5: 4, 6: 1}
W0 = sorted(w for k in WT for w in orbits[k])
wt = {w: WT[orb[w]] for w in W0}
print('n words', len(W0), 'total weight', sum(wt.values()), 'bound', sum(wt.values()) / 24, flush=True)
d = json.load(open('pairs_mine.json'))
adj = [int(x, 16) for x in d['adj']]          # incompatibility
W0mask = sum(1 << w for w in W0)
comp = {w: (W0mask & ~adj[w]) & ~(1 << w) for w in W0}   # compatible partners inside W0
ninc = sum(bin(W0mask & adj[w]).count('1') for w in W0) // 2
print('pairs inside W0', len(W0) * (len(W0) - 1) // 2, 'incompatible', ninc, 'compatible', len(W0) * (len(W0) - 1) // 2 - ninc, flush=True)
# (a) first-exceed heavy cliques
heavy = []
CAP = 2_000_000
def dfs(C, cw, cand):
    if len(heavy) > CAP:
        return
    x = cand
    while x:
        low = x & -x
        v = low.bit_length() - 1
        x ^= low
        nw = cw + wt[v]
        if nw > 24:
            heavy.append(C + [v])
        else:
            dfs(C + [v], nw, cand & comp[v] & ~((low << 1) - 1))
dfs([], 0, W0mask)
print('first-exceed heavy cliques', len(heavy), 'capped' if len(heavy) > CAP else 'complete', flush=True)
import collections
print('sizes', collections.Counter(len(h) for h in heavy))
minimal = [h for h in heavy if sum(wt[v] for v in h) - min(wt[v] for v in h) <= 24]
print('of which inclusion-minimal', len(minimal), collections.Counter(len(h) for h in minimal), flush=True)
O = L.Oracle('SCS')
res_h = []
for h in heavy:
    T = sum(1 << v for v in h)
    E = L.gens_of(T)
    lpv = L.lp_value(E)
    v, _ = O.value(E)
    res_h.append((h, lpv, v))
mx = max(r[2] for r in res_h) if res_h else None
feas = [r for r in res_h if r[2] > -1e-6]
print('heavy cliques: max SDP value %.3e, feasible %d (want 0), min |value| %.3e' % (mx, len(feas), min(abs(r[2]) for r in res_h)), flush=True)
if feas:
    print('FEASIBLE HEAVY:', feas[:5])
# attainment of 24: some excludable set of weight exactly 24 among compatible pairs/triples
att = []
for w in W0:
    for u in L.bits(comp[w]):
        if u > w and wt[w] + wt[u] == 24:
            att.append((w, u)); break
    if len(att) > 3:
        break
print('examples of compatible pairs of weight 24:', att[:3], flush=True)
# (b) primal
cg = json.load(open('../../../e57/unresolved/cg_sub_02456.json'))
assert cg['n_words'] == 126
cols = []
bad = []
vals = []
for hx in cg['cols']:
    m = int(hx, 16)
    T = sum(1 << W0[i] for i in L.bits(m))
    E = L.gens_of(T)
    v, _ = O.value(E)
    vals.append(v)
    if v < -1e-7:
        bad.append((hx, v))
    cols.append([W0.index(w) for w in L.bits(T)])
print('columns', len(cols), 'not excludable by my oracle:', len(bad), 'min value %.2e' % min(vals), flush=True)
n0 = len(W0)
A = np.zeros((n0, len(cols)))
for j, c in enumerate(cols):
    A[c, j] = 1
res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(n0), bounds=[(0, None)] * len(cols), method='highs')
print('covering LP over verified columns:', res.status, res.fun, flush=True)
mu = -res.ineqlin.marginals
print('LP dual weights by orbit:', {k: sorted(set(round(float(mu[W0.index(w)]), 6) for w in orbits[k])) for k in WT}, flush=True)
json.dump({'n_words': len(W0), 'total_weight': sum(wt.values()), 'incompatible_pairs_in_W0': ninc,
           'heavy_first_exceed': len(heavy), 'heavy_minimal': len(minimal),
           'heavy_minimal_sizes': dict(collections.Counter(len(h) for h in minimal)),
           'heavy_max_sdp_value': mx, 'heavy_feasible': len(feas),
           'primal_columns': len(cols), 'primal_columns_not_excludable': len(bad), 'primal_lp': res.fun,
           'time_s': round(time.time() - t0, 1)}, open('check126.json', 'w'), indent=1)
print('done %.1fs' % (time.time() - t0))
