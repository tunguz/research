#!/usr/bin/env python3
"""Farley lower bounds for the hard (all-unimodular) seven-basis orbits.
Same bound as lb7.py (subset column generation, best-first pricing with a
node/time budget, Farley bound sum(mu)/max(1,U_up) valid at every
iteration, FastCone oracle erring on the feasible side), plus
  * vectorised pricing (pricing_np.py),
  * symmetrisation: U is a union of word orbits of the configuration's
    stabiliser, and every priced column is added with all its images.
Numerical.  Usage: lb_hard.py LIB I,J,K,... OUT.jsonl [total_seconds] [usizes]"""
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
    from pricing_np import price_best_first_np
    lib = sys.argv[1]
    idx = tuple(int(t) for t in sys.argv[2].split(','))
    out = sys.argv[3]
    total = float(sys.argv[4]) if len(sys.argv) > 4 else 1800
    usizes = [int(x) for x in (sys.argv[5] if len(sys.argv) > 5 else '400,900,0').split(',')]
    thr = 6.0
    t0 = time.time()
    C = Config(alice_from(lib, idx))
    nb = len(C.words)
    proj = list(C.candidate_masks(include_free=False))
    base = PC.Cone(C, None)
    cone = FCn.FastCone(base)
    elig = [0] * nb
    for g, m in enumerate(cone.masks):
        x = m
        while x:
            low = x & -x
            elig[low.bit_length() - 1] |= 1 << g
            x ^= low
    wps = symm.word_perms(lib, idx)
    # word orbits
    orb = [-1] * nb
    orbits = []
    for w in range(nb):
        if orb[w] < 0:
            cur = [w]; orb[w] = len(orbits); st = [w]
            while st:
                u = st.pop()
                for p in wps:
                    v = p[u]
                    if orb[v] < 0:
                        orb[v] = len(orbits); cur.append(v); st.append(v)
            orbits.append(sorted(cur))
    rng = random.Random(17)
    order = list(range(len(orbits)))
    rng.shuffle(order)
    logf = open(os.path.join(HERE, 'logs', 'lbhard_%s_%s.log' % (lib, '-'.join(map(str, idx)))), 'a')
    rec = {'lib': lib, 'idx': list(idx), 'n_words': nb, 'stabilizer': len(wps), 'word_orbits': len(orbits),
           'n_generators': len(cone.masks), 'n_lines': cone.nl, 'n_proj_masks': len(proj), 'tries': []}
    best_overall = 0.0
    for us in usizes:
        U = []
        if us == 0 or us >= nb:
            U = list(range(nb))
        else:
            for o in order:
                U += orbits[o]
                if len(U) >= us:
                    break
            U.sort()
        Umask = 0
        for w in U:
            Umask |= 1 << w
        pos = {w: i for i, w in enumerate(U)}

        def compress(m):
            o = 0
            x = m & Umask
            while x:
                low = x & -x
                o |= 1 << pos[low.bit_length() - 1]
                x ^= low
            return o
        cols = maximal_masks([symm.apply_perm(m, p) & Umask for m in proj for p in wps] + [1 << w for w in U])
        best_lb, status, it, bmu = 0.0, 'time', 0, None
        while True:
            rem = total - (time.time() - t0)
            if rem <= 5:
                status = 'time-limit'
                break
            tstar, muU = PC.lp_dual([compress(c) for c in cols], len(U))
            mu = np.zeros(nb)
            for w, i in pos.items():
                mu[w] = muU[i]
            ordw = [int(i) for i in np.argsort(-mu)]
            best, bestT, Uup, nodes, exact = price_best_first_np(mu, elig, cone, 20000, ordw,
                                                                 time_cap=min(180.0, rem))
            lb = float(mu.sum() / max(1.0, Uup))
            if lb > best_lb:
                best_lb = lb
                bmu = {'sum_mu': float(mu.sum()), 'U_up': float(Uup), 'exact_pricing': exact,
                       'mu': [[int(w), float(mu[w])] for w in np.nonzero(mu > 1e-12)[0]]}
            print(json.dumps({'U': len(U), 'it': it, 'lp': tstar, 'best': best, 'Uup': Uup, 'exact': exact,
                              'nodes': nodes, 'lb': lb, 'best_lb': best_lb, 'ncols': len(cols),
                              'oracle': len(cone.cache), 't': round(time.time() - t0, 1)}), file=logf, flush=True)
            it += 1
            if best_lb > thr + 1e-6:
                status = 'lb>thr'
                break
            if exact and best <= 1 + 1e-7:
                status = 'converged'
                best_lb = max(best_lb, float(tstar))
                break
            if bestT is None or best <= 1 + 1e-7:
                status = 'no-column'
                break
            E = bestT[1]
            clo = (1 << nb) - 1
            for g in range(len(cone.masks)):
                if (E >> g) & 1:
                    clo &= cone.masks[g]
            cols = maximal_masks(cols + [symm.apply_perm(clo, p) & Umask for p in wps])
        rec['tries'].append({'usize': len(U), 'lb': best_lb, 'status': status, 'iters': it})
        if best_lb > best_overall:
            best_overall = best_lb
            rec['best_mu'] = bmu
        if best_overall > thr + 1e-6 or len(U) == nb:
            break
    rec['lb'] = best_overall
    rec['verdict'] = 'lb>thr' if best_overall > thr + 1e-6 else 'unresolved'
    rec['oracle_calls'] = len(cone.cache)
    rec['oracle_odd_status'] = cone.odd
    rec['time'] = time.time() - t0
    rec['err'] = None
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps({k: v for k, v in rec.items() if k != 'best_mu'}), flush=True)


if __name__ == '__main__':
    main()
