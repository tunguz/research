#!/usr/bin/env python3
"""Verifier F1-2, part 4 (process B): d334 = diag(.3,.3,.4).
 (a) the track's 40-set integer cover: each set feasible at d334 (own dual separation and
     own primal fit) and union = all words;
 (b) own clique search for pairwise-incompatible words (lower bound for the fractional cover)
     on a candidate pool: words of the small cover columns + clique words of nearby points +
     a random sample.  Writes check_d334.json."""
import os, sys, json, itertools, time
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep import Model, G_from_json
from clique import max_clique

OUT = os.path.dirname(os.path.abspath(__file__))
LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def main():
    t0 = time.time()
    m = Model()
    G = np.diag([0.3, 0.3, 0.4]).astype(complex)
    rec = [json.loads(l) for l in open(LAND + '/cg_landscape_d334,X.jsonl')]
    rec = [r for r in rec if r['label'] == 'd334'][0]
    cols = rec['int_cols']
    res = {'n_cols': len(cols), 'sizes': [len(c) for c in cols]}
    cov = np.zeros(m.NW, bool)
    feas = []
    for c in cols:
        cov[c] = True
        lines, slots = m.elig_set(c)
        val, z = m.separate(G, lines, slots)
        cert = m.certify_infeasible(G, lines, slots, z) if (val is not None and val < -1e-7) else None
        r = m.set_feasible_primal(G, c)
        feas.append({'size': len(c), 'dual_min': float(val), 'infeas_cert': cert, 'primal_resid': float(r)})
    res['cover_all'] = bool(cov.all())
    res['cols_feasible_all'] = all((f['infeas_cert'] is None or f['infeas_cert'] > -1e-7) and f['primal_resid'] < 1e-5 for f in feas)
    res['max_primal_resid'] = max(f['primal_resid'] for f in feas)
    res['min_dual'] = min(f['dual_min'] for f in feas)
    print('cover', res['cover_all'], res['cols_feasible_all'], res['max_primal_resid'], res['min_dual'], flush=True)
    json.dump(res, open(OUT + '/check_d334.json', 'w'), indent=1)
    # (b) clique search
    cl = {}
    cl.update(json.load(open(LAND + '/point_clique.json')))
    cl.update(json.load(open(LAND + '/point_clique_b.json')))
    pool = set()
    for c in cols:
        if len(c) <= 16:
            pool |= set(c)
    for lab in ['seg0.3083', 'X10', 'X8', 'X0']:
        pool |= set(cl[lab]['clique'])
    rng = np.random.default_rng(12345)
    pool |= set(int(x) for x in rng.choice(m.NW, 120, replace=False))
    pool = sorted(pool)
    n = len(pool)
    res['pool_size'] = n
    print('pool', n, flush=True)
    nbrs = [0] * n
    for a, b in itertools.combinations(range(n), 2):
        ok, val, cert = m.pair_incompatible(G, pool[a], pool[b])
        if ok:
            nbrs[a] |= 1 << b
            nbrs[b] |= 1 << a
    dens = sum(bin(x).count('1') for x in nbrs) / (n * (n - 1))
    res['incompat_density'] = dens
    print('graph done', round(time.time() - t0, 1), 'density', dens, flush=True)
    best, comp = max_clique(nbrs, n, 300)
    res['clique'] = [int(pool[i]) for i in best]
    res['clique_size'] = len(best)
    res['clique_complete_within_pool'] = comp
    # words of the singleton columns
    single = [c[0] for c in cols if len(c) == 1]
    res['singleton_words'] = single
    # are singleton words pairwise incompatible?
    ninc = 0
    for i, j in itertools.combinations(single, 2):
        ok, _, _ = m.pair_incompatible(G, i, j)
        ninc += ok
    res['singleton_pairs_incompatible'] = [ninc, len(single) * (len(single) - 1) // 2]
    res['time_s'] = time.time() - t0
    json.dump(res, open(OUT + '/check_d334.json', 'w'), indent=1)
    print('clique', len(best), comp, round(time.time() - t0, 1), flush=True)


if __name__ == '__main__':
    main()
