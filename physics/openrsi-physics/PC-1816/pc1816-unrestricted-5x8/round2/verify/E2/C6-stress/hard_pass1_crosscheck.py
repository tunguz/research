#!/usr/bin/env python3
"""(pass-1 variant, node budget from $NODEBUDGET) Cross-check of the re-priced pass-2 weights of the two all-unimodular orbits
with E2's OWN bottom-up pricing (lb7.price_best_first + fastcone.FastCone, the
oracle used for the 110 accepted bounds), large node budget; plus feasibility
of the heaviest set found, re-tested with povm_check.Cone (CVXPY + Clarabel)
and CVXPY + SCS.  Numerical.  Output hard_pass1_crosscheck.json"""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
E2 = os.path.join(ROOT, 'round2', 'e57', 'seven')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, E2)
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))


def main():
    import warnings
    warnings.filterwarnings('ignore')
    from common import alice_from, Config, PC
    import fastcone as FCn
    import lb7
    import cvxpy as cp
    out = {}
    for l in open(os.path.join(E2, 'results', 'lb7_pass1.jsonl')):
        r = json.loads(l)
        idx = tuple(r['idx'])
        if r['lb'] > 6:
            continue
        t = time.time()
        C = Config(alice_from('e57', idx))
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
        mu = np.zeros(nb)
        for w, x in r['best_mu']['mu']:
            mu[int(w)] = x
        order = [int(i) for i in np.argsort(-mu)]
        best, bestT, Uup, nodes, exact = lb7.price_best_first(mu, elig, cone, int(os.environ.get('NODEBUDGET', '300000')), order)
        T, E = bestT
        # re-test feasibility of E with the CVXPY-based reference cone (Clarabel via CVXPY)
        ref = base.feasible(E)
        # and with SCS
        idxg = [g for g in range(len(cone.masks)) if (E >> g) & 1]
        Ls = [g for g in idxg if g < cone.nl]
        Ps = [g - cone.nl for g in idxg if g >= cone.nl]
        c = cp.Variable(len(Ls), nonneg=True) if Ls else None
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
        expr = 0
        if Ls:
            expr = expr + sum(c[q] * np.outer(cone.lines[g], cone.lines[g].conj()) for q, g in enumerate(Ls))
        for X, p in zip(Xs, Ps):
            U = cone.planes[p]
            expr = expr + U @ X @ U.conj().T
        prob = cp.Problem(cp.Minimize(cp.norm(expr - np.eye(3), 'fro')), [X >> 0 for X in Xs])
        prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
        out['-'.join(map(str, idx))] = {
            'stored_sum_mu': r['best_mu']['sum_mu'], 'stored_U_up': r['best_mu']['U_up'], 'stored_lb': r['lb'],
            'lb7_bottom_up_best': best, 'lb7_bottom_up_U_up': Uup, 'exact': exact, 'nodes': nodes,
            'farley_lb_with_lb7_pricing': float(mu.sum() / max(1.0, Uup)),
            'heaviest_set_words': [list(C.words[w]) for w in T], 'heaviest_set_size': len(T),
            'heaviest_set_feasible_povm_check_Cone': bool(ref), 'heaviest_set_dist_scs': float(prob.value),
            'oracle_calls': len(cone.cache), 'oracle_odd': cone.odd, 'time': round(time.time() - t, 1)}
        print(idx, out['-'.join(map(str, idx))], flush=True)
    json.dump(out, open(os.path.join(HERE, 'hard_pass1_crosscheck.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
