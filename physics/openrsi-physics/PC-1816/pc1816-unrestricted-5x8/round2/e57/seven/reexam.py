#!/usr/bin/env python3
"""Re-examination of near-threshold Farley bounds (within 0.05 of the target).

(a) converged run: full column generation over ALL words (no subset), exact
    best-first pricing with a large node budget, no early stop at the
    threshold; reports the best Farley bound and, if pricing proves that no
    POVM column has weight > 1, the converged restricted-LP value;
(b) second solver: for the dual vector mu that gave the best bound (from
    (a)), recompute U = max_T mu(T) over POVM-feasible word sets T with a
    DIFFERENT feasibility oracle: CVXPY + SCS primal feasibility of
    G = I in cone(E) (round-one povm_check.Cone construction; only an 'infeasible'
    status is read as infeasible, every other status as feasible - the safe
    direction), and exact (unbudgeted) best-first search.  The Farley bound
    sum(mu)/max(1, U_scs) is valid for any mu >= 0, so it needs no LP accuracy.
Numerical.  Usage: reexam.py JOBS.json OUT.jsonl [--tl 900] [--procs 2]"""
import argparse
import json
import os
import sys
import time
from multiprocessing import Pool

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))


class SCSCone:
    """Same generators as povm_check.Cone; feasibility by CVXPY + SCS."""
    def __init__(self, base):
        self.base = base
        self.masks = base.masks
        self.nl = base.nl
        self.cache = {}
        self.statuses = {}

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        import numpy as np
        import cvxpy as cp
        b = self.base
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        if not idx:
            self.cache[E] = False
            return False
        span = [b.lines[g] for g in Ls] + [v for p in Ps for v in b.planes[p].T]
        if np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            self.cache[E] = False        # cannot span C^3: exactly infeasible
            self.statuses['rank'] = self.statuses.get('rank', 0) + 1
            return False
        expr = 0
        cons = []
        if Ls:
            c = cp.Variable(len(Ls), nonneg=True)
            expr = expr + sum(c[q] * np.outer(b.lines[g], b.lines[g].conj()) for q, g in enumerate(Ls))
        for p in Ps:
            X = cp.Variable((2, 2), hermitian=True)
            U = b.planes[p]
            expr = expr + U @ X @ U.conj().T
            cons.append(X >> 0)
        prob = cp.Problem(cp.Minimize(0), [expr == np.eye(3)] + cons)
        try:
            prob.solve(solver=cp.SCS, eps_abs=1e-8, eps_rel=1e-8, max_iters=20000)
            st = prob.status
        except Exception as e:
            st = 'error'
        self.statuses[st] = self.statuses.get(st, 0) + 1
        ok = st != 'infeasible'
        self.cache[E] = ok
        return ok


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    import numpy as np
    lib, idx, thr, tl, budget = arg
    import lb7
    from common import alice_from, Config, PC
    import fastcone as FCn
    t = time.time()
    rec = {'lib': lib, 'idx': list(idx), 'thr': thr}
    try:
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
        lb, lp, status, hist, bmu = lb7.subset_cg(C, cone, elig, list(range(nb)), 1e9, tl, budget, max_iter=5000)
        rec['converged_run'] = {'lb': lb, 'restricted_lp': lp, 'status': status, 'iters': len(hist),
                                'last': hist[-3:], 'time': time.time() - t, 'oracle_calls': len(cone.cache),
                                'oracle_odd': cone.odd}
        rec['best_mu_clarabel'] = bmu
        # (b) SCS re-pricing at the best mu (exact search, no budget)
        t2 = time.time()
        mu = np.zeros(nb)
        for w, v in bmu['mu']:
            mu[w] = v
        sc = SCSCone(base)
        order = [int(i) for i in np.argsort(-mu)]
        best, bestT, Uup, nodes, exact = lb7.price_best_first(mu, elig, sc, 10 ** 9, order)
        rec['scs_check'] = {'sum_mu': float(mu.sum()), 'U_scs': best, 'exact': exact, 'nodes': nodes,
                            'lb_scs': float(mu.sum() / max(1.0, best)), 'U_clarabel': bmu['U_up'],
                            'oracle_calls': len(sc.cache), 'statuses': sc.statuses, 'time': time.time() - t2}
        rec['err'] = None
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('jobs')
    ap.add_argument('out')
    ap.add_argument('--thr', type=float, default=6.0)
    ap.add_argument('--tl', type=float, default=900)
    ap.add_argument('--budget', type=int, default=200000)
    ap.add_argument('--procs', type=int, default=2)
    args = ap.parse_args()
    jobs = [(l, tuple(i)) for l, i in json.load(open(args.jobs))]
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, args.thr, args.tl, args.budget) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs, maxtasksperchild=4) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            cr = r.get('converged_run') or {}
            sc = r.get('scs_check') or {}
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], 'conv-run lb %.4f' % cr.get('lb', -1),
                  cr.get('status'), 'lp', cr.get('restricted_lp'), '| scs lb %.4f' % sc.get('lb_scs', -1),
                  'U_scs', sc.get('U_scs'), 'U_cl', sc.get('U_clarabel'), sc.get('statuses'),
                  '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
