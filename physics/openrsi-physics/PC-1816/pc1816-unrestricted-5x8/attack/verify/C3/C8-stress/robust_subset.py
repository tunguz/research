#!/usr/bin/env python3
"""Re-run the track's subset column generation (same subset, same pricing DFS)
with a ROBUSTIFIED feasibility oracle: a generator set E is feasible if the
track's Clarabel feasibility SDP says so OR the least-squares distance
min ||G - sum c l l* - sum U X U*||_F (c >= 0, X >= 0) is below RESID_TOL.
Then verify the final dual with c8_lib.verify_dual.
Usage: python -B robust_subset.py NAME SIZE SEED STATE OUTJSON [RESID_TOL]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8_lib as L  # noqa: E402


def make_cone(C, G, tol):
    import povm_check as PC
    import cvxpy as cp

    class RCone(PC.Cone):
        n_rescued = 0
        rescued = []

        def feasible(self, E):
            if E in self.cache:
                return self.cache[E]
            ok = PC.Cone.feasible(self, E)
            if ok:
                return ok
            idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
            Ls = [g for g in idx if g < self.nl]
            Ps = [g - self.nl for g in idx if g >= self.nl]
            if not idx:
                return False
            c = cp.Variable(len(Ls), nonneg=True) if Ls else None
            Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
            expr = 0
            if Ls:
                expr = expr + sum(c[q] * np.outer(self.lines[g], self.lines[g].conj()) for q, g in enumerate(Ls))
            for X, p in zip(Xs, Ps):
                U = self.planes[p]
                expr = expr + U @ X @ U.conj().T
            prob = cp.Problem(cp.Minimize(cp.norm(expr - self.G, 'fro')), [X >> 0 for X in Xs])
            try:
                prob.solve(solver=cp.CLARABEL)
                r = float(prob.value)
            except Exception:
                r = 1.0
            if r < tol:
                self.cache[E] = True
                RCone.n_rescued += 1
                RCone.rescued.append((E, r))
                return True
            return False
    return RCone(C, G), RCone


def main():
    import povm_check as PC
    nm, size, seed, state, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
    tol = float(sys.argv[6]) if len(sys.argv) > 6 else 1e-8
    al = L.load_cfg(nm)
    C = L.FC.Config(al)
    nb = len(C.words)
    r = L.load_res(nm)
    G = None if state == 'I' else L.wpoint_G(r)
    S, crit = L.subset_rule(C, size, seed)
    cone, RC = make_cone(C, G, tol)
    cols = [1 << w for w in S]
    t = time.time()
    done = False
    hist = []
    for it in range(300):
        val, muS = L.lp_dual_subset(cols, S)
        mu = np.zeros(nb)
        for i, w in enumerate(S):
            mu[w] = muS[i]
        found, wbest, nodes = PC.max_weight_feasible(C, mu, cone, 1.0, node_limit=2_000_000)
        hist.append((it, float(val), float(wbest)))
        print(it, val, wbest, 'rescued', RC.n_rescued, round(time.time() - t, 1), flush=True)
        if found is None:
            done = True
            break
        T, E = found
        cols.append(L.RE.closure_of(cone, nb, E))
    rec = {'name': nm, 'size': size, 'seed': seed, 'state': state, 'resid_tol': tol, 'lp': float(val), 'complete': done,
           'iters': it, 'time': round(time.time() - t, 1), 'n_rescued_sets': RC.n_rescued,
           'rescued_resid_max': max([x[1] for x in RC.rescued], default=None), 'hist': hist,
           'mu_support': {str(int(w)): float(mu[w]) for w in range(nb) if mu[w] > 1e-9}}
    json.dump(rec, open(outp, 'w'), indent=1)
    Gm = np.eye(3) if G is None else G
    gens = L.Gens(al, Gm)
    v = L.verify_dual(gens, mu)
    rec['verify'] = v
    json.dump(rec, open(outp, 'w'), indent=1)
    print('robust lp', val, 'complete', done, 'verify', {k: v[k] for k in v if k != 'violations'}, v['violations'][:5], flush=True)


if __name__ == '__main__':
    main()
