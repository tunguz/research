"""(i) S6 variants: P O (all 6 row permutations) and O^T as bases vs the 5 bases;
(ii) exclusion sets of Astra's two 8-outcome POVMs and of the POVM columns in
the integer cover; survivors of the nine 50-word projective bases."""
import itertools, json
import numpy as np
import c5lib as L
import povm_oracle as P

full = L.real_analogue()
bset = [frozenset(B) for B in full]
out = {}
s6 = []
for perm in itertools.permutations(range(3)):
    PO = [[L.O[perm[i]][j] for j in range(3)] for i in range(3)]
    B = frozenset(L.prim(tuple(PO[i][j] for i in range(3))) for j in range(3))
    s6.append({'perm': perm, 'equals_basis_index': [k for k, b in enumerate(bset) if b == B]})
OT = [[L.O[j][i] for j in range(3)] for i in range(3)]
BT = frozenset(L.prim(tuple(OT[i][j] for i in range(3))) for j in range(3))
out['S6_PO'] = s6
out['O_symmetric'] = OT == L.O
out['OT_equals_basis_index'] = [k for k, b in enumerate(bset) if b == BT]
print(out, flush=True)

cfg = L.Cfg(full)
o = P.Oracle(cfg)
def excl_of_vectors(vs):
    m = cfg.FULL
    for v in vs:
        m &= cfg.Hv(v)
    return m
# Astra tenth: (r, +-2, +-2) r in {1,3}; eleventh: swap first two coordinates
tenth = [(r, s * 2, t * 2) for r in (1, 3) for s in (1, -1) for t in (1, -1)]
eleventh = [(v[1], v[0], v[2]) for v in tenth]
for name, vs, wts in (('tenth', tenth, None), ('eleventh', eleventh, None)):
    # POVM identity check with weights 5/128 (r=1), 3/128 (r=3)
    from fractions import Fraction as Fr
    S = [[Fr(0)] * 3 for _ in range(3)]
    for v in vs:
        r = max(abs(v[0]), abs(v[1])) if name == 'eleventh' else abs(v[0])
        rr = v[0] if name == 'tenth' else v[1]
        w = Fr(5, 128) if abs(rr) == 1 else Fr(3, 128)
        for i in range(3):
            for j in range(3):
                S[i][j] += w * v[i] * v[j]
    mk = excl_of_vectors(vs)
    out[name] = {'sum_is_identity': S == [[1, 0, 0], [0, 1, 0], [0, 0, 1]], 'excluded_words': L.popcount(mk),
                 'closure_size_over_eligible': L.popcount(o.closure(o.E_of(mk)))}
    print(name, out[name], flush=True)
# survivors of the 9 projective 50-word bases in my integer cover / LP support
st = json.load(open('final_cert_results.json'))
cg = json.load(open('cg_state.json'))
cols = [int(c) for c in cg['cols']]
proj50 = [c for c, k in zip(cols, cg['kinds']) if k == 'proj' and L.popcount(c) == 50]
out['n_proj_50_masks'] = len(proj50)
# all 9-subsets of 50-word projective masks covering 240 words
res9 = {}
for sub in itertools.combinations(range(len(proj50)), 9):
    u = 0
    for j in sub:
        u |= proj50[j]
    surv = cfg.FULL & ~u
    res9[L.popcount(surv)] = res9.get(L.popcount(surv), 0) + 1
    if L.popcount(surv) == 3 and 'surv3' not in out:
        out['surv3'] = [cfg.words[w] for w in range(cfg.nw) if (surv >> w) & 1]
out['nine_subsets_survivor_hist'] = res9
print({k: v for k, v in out.items() if k in ('n_proj_50_masks', 'nine_subsets_survivor_hist', 'surv3')}, flush=True)
# largest excludable sets containing pairs / singles of the 3 survivors (closure of E(T))
sv = [cfg.words.index(tuple(w)) for w in out['surv3']]
pairs = {}
for k in (1, 2, 3):
    for T in itertools.combinations(sv, k):
        mk = 0
        for w in T:
            mk |= 1 << w
        E = o.E_of(mk)
        f = o.feasible(E)
        pairs[str([cfg.words[w] for w in T])] = {'excludable': f, 'closure_size': L.popcount(o.closure(E)) if f else None,
                                                 'exact': (o.exact_decomp(E) is not None) if f else 'cert'}
out['survivor_subsets'] = pairs
print(pairs, flush=True)
json.dump(out, open('misc_results.json', 'w'), indent=1, default=str)
