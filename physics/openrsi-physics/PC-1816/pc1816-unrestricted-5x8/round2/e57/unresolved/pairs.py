"""Pair-incompatibility graph at G = I: words w1, w2 adjacent iff no single
Bob POVM excludes both (I not in cone(elig(w1) & elig(w2)), certified by a
robustified dual certificate or the rank test; undecided -> no edge).
Pairs are evaluated on orbit representatives under the 36 word permutations.
Numerical (Clarabel SOCP)."""
import json, time, sys, numpy as np, core
eng = core.Engine()
nb = eng.nb
t0 = time.time()
perms = [np.array(p) for p in eng.wperms]
status = {}
nfe = nin = nun = 0
adj = [0] * nb
for w1 in range(nb):
    for w2 in range(w1 + 1, nb):
        key = min((min(p[w1], p[w2]), max(p[w1], p[w2])) for p in perms)
        st = status.get(key)
        if st is None:
            E = eng.elig[key[0]] & eng.elig[key[1]]
            # light oracle: rank -> cached certificates -> SDP (no feasible-set scan)
            r = eng.fcache.get(E)
            if r is None:
                saved = eng.feas_sets
                eng.feas_sets = []
                r = eng.feasible(E)
                eng.feas_sets = saved
            st = r[0]
            status[key] = st
        if st is False:
            adj[w1] |= 1 << w2
            adj[w2] |= 1 << w1
            nin += 1
        elif st is True:
            nfe += 1
        else:
            nun += 1
    if w1 % 100 == 0:
        print('row %d: incompatible %d compatible %d undecided %d orbit-keys %d sdps %d certs %d %.0fs' % (
            w1, nin, nfe, nun, len(status), eng.nsdp, len(eng.certs), time.time() - t0), flush=True)
print('pairs: incompatible %d compatible %d undecided %d  pair orbits %d  sdps %d  %.0fs' % (nin, nfe, nun, len(status), eng.nsdp, time.time() - t0), flush=True)
json.dump({'adj': [hex(a) for a in adj], 'incompatible': nin, 'compatible': nfe, 'undecided': nun}, open('pairs_graph.json', 'w'))
deg = [a.bit_count() for a in adj]
print('degree min/mean/max', min(deg), sum(deg) / nb, max(deg))
