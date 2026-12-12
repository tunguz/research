#!/usr/bin/env python3
"""Farley lower bounds for the two all-unimodular seven-basis orbits, with
closed-set pricing (pricing_closed.py) and a seeded restricted master.

1. Seeding: random minimal feasible generator sets (start from all
   generators, delete generators in random order while G = I stays in the
   cone), their closures and all stabiliser images are added as columns
   (every closure of a feasible generator set is a POVM-feasible word set).
2. Column generation over ALL words: restricted LP duals mu, closed-set
   best-first pricing on supp(mu) with a node/time budget, Farley bound
   sum(mu)/max(1, U_up) at every iteration (valid also when the budget is
   exhausted, see pricing_closed.py); the best closure (+ images) is added.
FastCone oracle (errs on the feasible side; safe for the bound).  Numerical.
Usage: lb_hard2.py LIB I,J,... OUT.jsonl TOTAL_SECONDS NSEED"""
import json
import os
import random
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))


def main():
    import warnings
    warnings.filterwarnings('ignore')
    import numpy as np
    from common import alice_from, Config, PC, maximal_masks
    import fastcone as FCn
    import symm
    from pricing_closed import price_closed
    lib = sys.argv[1]
    idx = tuple(int(t) for t in sys.argv[2].split(','))
    out = sys.argv[3]
    total = float(sys.argv[4])
    nseed = int(sys.argv[5])
    thr = 6.0
    t0 = time.time()
    C = Config(alice_from(lib, idx))
    nb = len(C.words)
    proj = list(C.candidate_masks(include_free=False))
    base = PC.Cone(C, None)
    cone = FCn.FastCone(base)
    ng = len(cone.masks)
    wps = symm.word_perms(lib, idx)
    logf = open(os.path.join(HERE, 'logs', 'lbhard2_%s_%s.log' % (lib, '-'.join(map(str, idx)))), 'a')

    def closure(E):
        c = (1 << nb) - 1
        for g in range(ng):
            if (E >> g) & 1:
                c &= cone.masks[g]
        return c
    rng = random.Random(23)
    allE = (1 << ng) - 1
    seeds = []
    sizes = []
    for s in range(nseed):
        order = list(range(ng))
        rng.shuffle(order)
        E = allE
        for g in order:
            E2 = E & ~(1 << g)
            if E2 and cone.feasible(E2):
                E = E2
        c = closure(E)
        seeds.append(c)
        sizes.append(bin(c).count('1'))
        if time.time() - t0 > 0.25 * total:
            break
    print(json.dumps({'seeding': len(seeds), 'max_size': max(sizes), 'mean_size': float(np.mean(sizes)),
                      't': round(time.time() - t0, 1)}), file=logf, flush=True)
    cols = maximal_masks([symm.apply_perm(m, p) for m in proj + seeds for p in wps] + [1 << w for w in range(nb)])
    rec = {'lib': lib, 'idx': list(idx), 'n_words': nb, 'stabilizer': len(wps), 'n_generators': ng,
           'n_lines': cone.nl, 'n_proj_masks': len(proj), 'seeds': len(seeds), 'seed_max_size': max(sizes),
           'seed_mean_size': float(np.mean(sizes))}
    best_lb, it, status, bmu = 0.0, 0, 'time-limit', None
    hist = []
    while True:
        rem = total - (time.time() - t0)
        if rem <= 5:
            break
        tstar, mu = PC.lp_dual(cols, nb)
        best, bestCE, Uup, nodes, exact = price_closed(mu, cone.masks, cone, 200000, time_cap=min(240.0, rem))
        lb = float(mu.sum() / max(1.0, Uup))
        if lb > best_lb:
            best_lb = lb
            bmu = {'sum_mu': float(mu.sum()), 'U_up': float(Uup), 'exact_pricing': exact,
                   'mu': [[int(w), float(mu[w])] for w in np.nonzero(mu > 1e-12)[0]]}
        h = {'it': it, 'lp': float(tstar), 'supp': int((mu > 1e-9).sum()), 'best': best, 'Uup': Uup,
             'exact': exact, 'nodes': nodes, 'lb': lb, 'best_lb': best_lb, 'ncols': len(cols),
             'oracle': len(cone.cache), 't': round(time.time() - t0, 1)}
        hist.append(h)
        print(json.dumps(h), file=logf, flush=True)
        it += 1
        if best_lb > thr + 1e-6:
            status = 'lb>thr'
            break
        if exact and best <= 1 + 1e-7:
            status = 'converged'
            best_lb = max(best_lb, float(tstar))
            break
        if bestCE is None or best <= 1 + 1e-7:
            status = 'no-column'
            break
        c = closure(bestCE[1])
        cols = maximal_masks(cols + [symm.apply_perm(c, p) for p in wps])
    rec.update({'lb': best_lb, 'status': status, 'iters': it, 'last': hist[-3:], 'best_mu': bmu,
                'verdict': 'lb>thr' if best_lb > thr + 1e-6 else 'unresolved',
                'oracle_calls': len(cone.cache), 'oracle_odd_status': cone.odd,
                'time': time.time() - t0, 'err': None,
                'tries': [{'usize': nb, 'lb': best_lb, 'status': status, 'iters': it}]})
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps({k: v for k, v in rec.items() if k != 'best_mu'}), flush=True)


if __name__ == '__main__':
    main()
