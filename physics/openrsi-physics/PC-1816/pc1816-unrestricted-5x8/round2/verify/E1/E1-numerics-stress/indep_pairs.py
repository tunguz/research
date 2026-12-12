"""Independent pair-incompatibility graph at G = I (no symmetry reduction):
for all 265,356 word pairs, E = elig(w1) & elig(w2) with independently built
generators; distinct E decided by the dual SOCP of indep.Geo.decide.
Compares with the track's pairs_graph.json edge by edge.  Numerical."""
import json
import time
from collections import Counter

import numpy as np

import indep

TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'

if __name__ == '__main__':
    t0 = time.time()
    geo = indep.Geo(indep.alice_bases())
    nb = geo.nb
    inc = Counter(len(p) for p in geo.inc[:geo.nl])
    print('nb', nb, 'lines', geo.nl, 'planes', len(geo.planes), 'line incidence histogram', dict(inc), flush=True)
    # all pairs
    Es = {}
    for w1 in range(nb):
        e1 = geo.elig[w1]
        for w2 in range(w1 + 1, nb):
            E = e1 & geo.elig[w2]
            Es.setdefault(E, []).append((w1, w2))
    print('distinct E over pairs', len(Es), '%.0fs' % (time.time() - t0), flush=True)
    verdict = {}
    vals = []
    nun = 0
    for i, E in enumerate(Es):
        v, val, info = geo.decide(E)
        verdict[E] = v
        vals.append((val, v))
        if v is None:
            nun += 1
            print('UNDECIDED', bin(E).count('1'), info, flush=True)
        if i % 2000 == 0:
            print('  decided %d/%d undecided %d %.0fs' % (i, len(Es), nun, time.time() - t0), flush=True)
    adj = [0] * nb
    ninc = ncomp = nund = 0
    for E, prs in Es.items():
        v = verdict[E]
        for (w1, w2) in prs:
            if v is False:
                adj[w1] |= 1 << w2
                adj[w2] |= 1 << w1
                ninc += 1
            elif v is True:
                ncomp += 1
            else:
                nund += 1
    # margins: smallest |value| among infeasible, largest |value| among feasible
    inf_vals = sorted(-val for val, v in vals if v is False)
    feas_vals = sorted(abs(val) for val, v in vals if v is True)
    print('pairs: incompatible %d compatible %d undecided %d' % (ninc, ncomp, nund), flush=True)
    print('smallest certified gap (|min Tr H| among infeasible E):', inf_vals[:5])
    print('largest |value| among feasible E:', feas_vals[-5:])
    # compare with track graph (same word ordering: itertools.product over bases in LS order)
    d = json.load(open(TR + '/pairs_graph.json'))
    tadj = [int(a, 16) for a in d['adj']]
    diff = sum((a ^ b).bit_count() for a, b in zip(adj, tadj)) // 2
    print('edge differences vs track pairs_graph.json:', diff, flush=True)
    json.dump({'incompatible': ninc, 'compatible': ncomp, 'undecided': nund, 'distinct_E': len(Es),
               'edge_differences_vs_track': diff, 'smallest_infeasible_gaps': inf_vals[:20],
               'largest_feasible_abs_values': feas_vals[-20:], 'adj': [hex(a) for a in adj],
               'time_s': time.time() - t0}, open('indep_pairs.json', 'w'))
    print('done %.0fs' % (time.time() - t0))
