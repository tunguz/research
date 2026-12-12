"""Consistency control: Cabello's 5 bases at G = I need exactly 9 Bob settings
(known), so the independent pair-incompatibility graph must have clique number
<= 9 (a clique of c pairwise-incompatible words forces c settings).  Uses the
same independent oracle (indep.Geo) and the from-scratch Ostergard routine.
Also reports an explicit 9-setting check is NOT done here.  Numerical."""
import json, time
import numpy as np
import indep
from clique_sanity import oster
t0 = time.time()
w = np.exp(2j * np.pi / 3)
F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]
def flip(v, k):
    v = v.copy(); v[k] = -v[k]; return v
alice = [list(np.eye(3, dtype=complex)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
geo = indep.Geo(alice)
nb = geo.nb
adj = [0] * nb
cache = {}
und = 0
for a in range(nb):
    for b in range(a + 1, nb):
        E = geo.elig[a] & geo.elig[b]
        v = cache.get(E)
        if v is None:
            v = geo.decide(E)[0]
            cache[E] = v
        if v is None:
            und += 1
        if v is False:
            adj[a] |= 1 << b; adj[b] |= 1 << a
ne = sum(x.bit_count() for x in adj) // 2
deg = [x.bit_count() for x in adj]
o = sorted(range(nb), key=lambda v: (deg[v], v))
cl = oster(adj, nb, o)
print(json.dumps({'config': 'Cabello', 'words': nb, 'incompatible_pairs': ne, 'undecided': und, 'clique_number': cl, 'time_s': time.time() - t0}))
json.dump({'config': 'Cabello', 'words': nb, 'incompatible_pairs': ne, 'undecided': und, 'clique_number': cl,
           'expected': '<= 9', 'time_s': time.time() - t0}, open('control_cabello_pairs.json', 'w'), indent=1)
