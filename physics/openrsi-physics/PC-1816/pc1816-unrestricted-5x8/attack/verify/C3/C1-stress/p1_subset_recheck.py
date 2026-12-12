#!/usr/bin/env python3
"""Stress test of the subset lower bound for mubF6_s4:000|001|002|004 (m=5, target 8).

The track reports LB 9.0 from a 40-word subset (seed 1).  This script
 (1) reproduces the subset column generation (same subset rule) and keeps the final dual mu;
 (2) re-prices that dual with a LENIENT cone oracle (feasible iff the least-squares
     residual min ||sum generators - G||_F over the cone is <= 1e-5), to detect columns
     that the strict Clarabel feasibility test might have rejected as infeasible;
 (3) repeats with other subset seeds (2, 3) to see whether the bound exceeds 9.
Writes results incrementally to p1_results.json in this folder.  Numerical.
"""
import json
import os
import sys
import time
import warnings

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import cg_subset as CS  # noqa: E402

warnings.filterwarnings('ignore')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p1_results.json')


def lenient_cone(PC, C, G=None, tol=1e-5):
    class Lenient(PC.Cone):
        def feasible(self, E):
            if E in self.cache:
                return self.cache[E]
            import cvxpy as cp
            idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
            Ls = [g for g in idx if g < self.nl]
            Ps = [g - self.nl for g in idx if g >= self.nl]
            if not idx:
                self.cache[E] = False
                return False
            expr = 0
            if Ls:
                c = cp.Variable(len(Ls), nonneg=True)
                expr = expr + sum(c[q] * np.outer(self.lines[g], self.lines[g].conj()) for q, g in enumerate(Ls))
            Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
            for X, p in zip(Xs, Ps):
                U = self.planes[p]
                expr = expr + U @ X @ U.conj().T
            D = expr - self.G
            prob = cp.Problem(cp.Minimize(cp.norm(cp.hstack([cp.real(cp.vec(D)), cp.imag(cp.vec(D))]), 2)),
                              [X >> 0 for X in Xs])
            try:
                prob.solve(solver=cp.CLARABEL)
                ok = prob.value is not None and prob.value <= tol
            except Exception:
                ok = False
            self.cache[E] = ok
            return ok
    return Lenient(C, G)


def subset_cg_keep_mu(al, S, node_limit=2_000_000, max_iter=300):
    import povm_check as PC
    C = FC.Config(al)
    nb = len(C.words)
    cone = PC.Cone(C, None)
    cols = [1 << w for w in S]
    for it in range(max_iter):
        val, muS = CS.lp_dual_subset(cols, S)
        mu = np.zeros(nb)
        for i, w in enumerate(S):
            mu[w] = muS[i]
        found, wbest, nodes = PC.max_weight_feasible(C, mu, cone, 1.0, node_limit=node_limit)
        if found is None:
            return val, True, it, mu, cols
        T, E = found
        cols.append(RE.closure_of(cone, nb, E))
    return val, False, max_iter, mu, cols


def main():
    import povm_check as PC
    name = 'mubF6_s4:000|001|002|004'
    cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', 'cfg_mubF6.json')))}
    al = FC.distinct_bases(RE.to_alice(cfgs[name]['alice']))
    C = FC.Config(al)
    nb = len(C.words)
    out = {'name': name, 'm': C.m, 'words': nb, 'runs': []}
    seeds = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [1, 2, 3]
    for sd in seeds:
        rng = np.random.default_rng(sd)
        others = list(range(nb))
        S = sorted(set(int(x) for x in rng.choice(others, size=40, replace=False)))
        t = time.time()
        try:
            val, done, it, mu, cols = subset_cg_keep_mu(al, S)
        except RuntimeError as e:
            out['runs'].append({'seed': sd, 'error': repr(e), 'time': round(time.time() - t, 1)})
            json.dump(out, open(OUT, 'w'), indent=1)
            continue
        rec = {'seed': sd, 'subset': S, 'lp': val, 'complete': done, 'iters': it, 'time': round(time.time() - t, 1),
               'mu_sum': float(mu.sum()), 'mu_support': int((mu > 1e-9).sum())}
        print(name, 'seed', sd, 'LP', val, 'complete', done, 'time', rec['time'], flush=True)
        # lenient re-pricing of the final dual
        t2 = time.time()
        lc = lenient_cone(PC, C, None, tol=1e-5)
        try:
            found, wbest, nodes = PC.max_weight_feasible(C, mu, lc, 1.0 + 1e-6, node_limit=2_000_000)
            rec['lenient_reprice'] = {'found_column_weight_gt_1': found is not None,
                                      'best_weight': float(wbest), 'nodes': nodes, 'sdps': len(lc.cache),
                                      'time': round(time.time() - t2, 1)}
            if found is not None:
                rec['lenient_reprice']['T'] = found[0]
        except RuntimeError as e:
            rec['lenient_reprice'] = {'error': repr(e)}
        print(' lenient reprice', rec['lenient_reprice'], flush=True)
        out['runs'].append(rec)
        json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
