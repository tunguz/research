#!/usr/bin/env python3
"""Farley lower bounds on the fractional POVM cover at G = I (arbitrary Bob
POVMs) for Alice configurations from a library.

Column generation restricted to word subsets U (the fractional cover of U is
a lower bound for the full instance, since a cover of all words covers U):
  restricted master over U (exact projective masks of types i-iv restricted
  to U, singletons of U), duals mu;
  BEST-FIRST pricing over POVM-feasible word sets inside supp(mu) with a node
  budget; U_up = max(incumbent, largest open bound) >= max_T mu(T) always,
  so  sum(mu) / max(1, U_up)  is a valid lower bound at every iteration.
The feasibility oracle is fastcone.FastCone (errs on the feasible side, the
safe direction for this bound).  Escalates |U| (e.g. 300, 700, 1400, all);
stops as soon as the bound exceeds THR + 1e-6, or on time caps.  Numerical
(HiGHS LP, Clarabel SOCP).
Usage: lb7.py JOBS.json OUT.jsonl --thr 6 --procs 2 --tl 240 --usizes 300,700,1400,0
(usize 0 = all words)."""
import argparse
import heapq
import json
import os
import random
import sys
import time
from multiprocessing import Pool

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))


def price_best_first(mu, elig, cone, node_budget, words_order):
    import numpy as np
    words = [w for w in words_order if mu[w] > 1e-9]
    allE = (1 << len(cone.masks)) - 1
    best, bestT = 0.0, None
    tot = float(sum(mu[w] for w in words))
    heap = [(-tot, 0.0, 0, (), allE)]
    nodes = 0
    while heap:
        negb, wT, pos, T, E = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            return best, bestT, best, nodes, True
        nodes += 1
        if nodes > node_budget:
            return best, bestT, max(best, b), nodes, False
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not cone.feasible(E2):
                continue
            wT2 = wT + mu[w]
            T2 = T + (w,)
            if wT2 > best:
                best, bestT = wT2, (T2, E2)
            rest = 0.0
            for w2 in words[q + 1:]:
                if E2 & elig[w2]:
                    rest += mu[w2]
            b2 = wT2 + rest
            if b2 > best + 1e-12:
                heapq.heappush(heap, (-b2, wT2, q + 1, T2, E2))
    return best, bestT, best, nodes, True


def subset_cg(C, cone, elig, U, thr, tl, node_budget, max_iter=400, log=None):
    import numpy as np
    from common import maximal_masks, PC
    nb = len(C.words)
    Umask = 0
    for w in U:
        Umask |= 1 << w
    pos = {w: i for i, w in enumerate(U)}

    def compress(m):
        out = 0
        x = m & Umask
        while x:
            low = x & -x
            out |= 1 << pos[low.bit_length() - 1]
            x ^= low
        return out
    cols = maximal_masks([m & Umask for m in C.proj_masks] + [1 << w for w in U])
    best_lb, hist = 0.0, []
    best_mu = None
    t0 = time.time()
    status = 'iter-cap'
    tstar = None
    for it in range(max_iter):
        tstar, muU = PC.lp_dual([compress(c) for c in cols], len(U))
        mu = np.zeros(nb)
        for w, i in pos.items():
            mu[w] = muU[i]
        order = [int(i) for i in np.argsort(-mu)]
        best, bestT, Uup, nodes, exact = price_best_first(mu, elig, cone, node_budget, order)
        lb = float(mu.sum() / max(1.0, Uup))
        if lb > best_lb:
            best_mu = {'sum_mu': float(mu.sum()), 'U_up': float(Uup), 'exact_pricing': exact,
                       'mu': [[int(w), float(mu[w])] for w in np.nonzero(mu > 1e-12)[0]]}
        best_lb = max(best_lb, lb)
        hist.append([it, round(float(tstar), 5), round(best, 5), round(Uup, 5), exact, nodes, round(lb, 5)])
        if log:
            print(json.dumps({'U': len(U), 'it': it, 'lp': tstar, 'best': best, 'Uup': Uup, 'exact': exact,
                              'nodes': nodes, 'lb': lb, 'best_lb': best_lb, 't': round(time.time() - t0, 1)}),
                  file=log, flush=True)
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
        clo = (1 << nb) - 1
        E = bestT[1]
        for g in range(len(cone.masks)):
            if (E >> g) & 1:
                clo &= cone.masks[g]
        cols = maximal_masks(cols + [clo & Umask])
        if time.time() - t0 > tl:
            status = 'time-limit'
            break
    return best_lb, tstar, status, hist, best_mu


def run_config(lib, idx, thr, tl_total, usizes, node_budget, seed=11, log=None):
    import numpy as np
    from common import alice_from, Config, PC
    import fastcone as FCn
    t = time.time()
    C = Config(alice_from(lib, idx))
    C.proj_masks = list(C.candidate_masks(include_free=False))
    nb = len(C.words)
    base = PC.Cone(C, None)
    cone = FCn.FastCone(base)
    elig = [0] * nb
    for g, m in enumerate(cone.masks):
        x = m
        while x:
            low = x & -x
            elig[low.bit_length() - 1] |= 1 << g
            x ^= low
    rec = {'lib': lib, 'idx': list(idx), 'thr': thr, 'n_words': nb, 'n_generators': len(cone.masks),
           'n_lines': cone.nl, 'tries': []}
    rng = random.Random(seed)
    best = 0.0
    for us in usizes:
        if us == 0 or us >= nb:
            U = list(range(nb))
        else:
            U = sorted(rng.sample(range(nb), us))
        rem = tl_total - (time.time() - t)
        if rem <= 5:
            break
        lb, lp, status, hist, bmu = subset_cg(C, cone, elig, U, thr, rem, node_budget, log=log)
        rec['tries'].append({'usize': len(U), 'lb': lb, 'restricted_lp': lp, 'status': status,
                             'iters': len(hist), 'last': hist[-3:]})
        if lb > best:
            rec['best_mu'] = bmu
        best = max(best, lb)
        if best > thr + 1e-6:
            break
        if len(U) == nb:
            break
    rec['lb'] = best
    rec['verdict'] = 'lb>thr' if best > thr + 1e-6 else 'unresolved'
    rec['oracle_calls'] = len(cone.cache)
    rec['oracle_odd_status'] = cone.odd
    rec['time'] = time.time() - t
    return rec


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, thr, tl, usizes, budget, logdir = arg
    t = time.time()
    try:
        log = None
        if logdir:
            log = open(os.path.join(logdir, 'lb_%s_%s.log' % (lib, '-'.join(map(str, idx)))), 'a')
        rec = run_config(lib, idx, thr, tl, usizes, budget, log=log)
        rec['err'] = None
        if log:
            log.close()
    except Exception:
        import traceback
        rec = {'lib': lib, 'idx': list(idx), 'err': traceback.format_exc()[-800:], 'time': time.time() - t}
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('jobs')
    ap.add_argument('out')
    ap.add_argument('--thr', type=float, default=6.0)
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--tl', type=float, default=240)
    ap.add_argument('--usizes', default='300,700,1400,0')
    ap.add_argument('--budget', type=int, default=4000)
    ap.add_argument('--logdir', default='')
    args = ap.parse_args()
    usizes = [int(x) for x in args.usizes.split(',')]
    jobs = [(l, tuple(i)) for l, i in json.load(open(args.jobs))]
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, args.thr, args.tl, usizes, args.budget, args.logdir) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs, maxtasksperchild=8) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'lb %.4f' % r.get('lb', -1), r.get('verdict'),
                  [(x['usize'], round(x['lb'], 4), x['status'], x['iters']) for x in r.get('tries', [])],
                  '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
