"""Small checks: (1) unit-weight max |T cap W0| over excludable T (track: 6); (2) orbits 2 and 4
pairwise incompatible; (3) 729/144."""
import json, collections
import e1lib as L
perms = json.load(open('sym_perms.json'))['perms']
orb, orbits = L.word_orbits(perms)
adj = [int(x, 16) for x in json.load(open('pairs_mine.json'))['adj']]
W0 = sorted(w for k in (0, 2, 4, 5, 6) for w in orbits[k])
W0m = sum(1 << w for w in W0)
comp = {w: (W0m & ~adj[w]) & ~(1 << w) for w in W0}
O = L.Oracle('SCS')
# (1) all cliques of the compatibility graph inside W0, sizes; test every clique of size 6 and 7 (first-exceed at 7)
cl = collections.defaultdict(list)
def dfs(C, cand):
    if len(C) >= 1:
        cl[len(C)].append(list(C))
    if len(C) == 7:
        return
    x = cand
    while x:
        low = x & -x; v = low.bit_length() - 1; x ^= low
        dfs(C + [v], cand & comp[v] & ~((low << 1) - 1))
dfs([], W0m)
print('clique counts by size (capped at 7):', {k: len(v) for k, v in sorted(cl.items())})
res = {}
for k in sorted(cl):
    if k < 5:
        continue
    vals = []
    for C in cl[k]:
        E = L.gens_of(sum(1 << v for v in C))
        v, _ = O.value(E)
        vals.append(v)
    nf = sum(1 for v in vals if v > -1e-7)
    res[k] = dict(cliques=len(cl[k]), feasible=nf, max_value=max(vals))
    print('size', k, res[k])
umax_W0 = max([k for k in res if res[k]['feasible'] > 0], default=None)
print('max |T cap W0| over excludable T =', umax_W0)
# (2)
O24 = orbits[2] + orbits[4]
ok = all((adj[a] >> b) & 1 for i, a in enumerate(O24) for b in O24[i + 1:])
print('orbits 2 and 4 (36 words) pairwise incompatible:', ok)
print('729/144 =', 729 / 144)
json.dump({'clique_counts_W0': {k: len(v) for k, v in cl.items()}, 'feasibility_by_size': res, 'max_overlap_W0_unit': umax_W0,
           'orbits_2_4_pairwise_incompatible': ok, 'uniform_bound': 729 / 144}, open('misc_checks.json', 'w'), indent=1)
