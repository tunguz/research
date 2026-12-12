#!/usr/bin/env python3
"""Independent spot-check of the G = I lower bounds cited by claim C4 for the
W = {I/3} orbits: greedy search for Alice words that are pairwise NOT jointly
excludable by one Bob POVM at G = I.  k such words force k Bob settings.

Pair test (complete generator list, written from scratch): one POVM excludes
both w1 and w2 at G iff
   G = sum_i c_i v_i v_i^dag + sum_{a common ray of w1, w2} U_a Y_a U_a^dag,
   c >= 0, Y_a >= 0 (2x2),
where v_i = conj(r1 x r2) over all pairs of distinct rays r1 in w1, r2 in w2
(every rank-one POVM term must annihilate a ray of each word; if it is not a
common ray, it is orthogonal to two distinct rays, hence parallel to their
common perpendicular).  No common ray: LP (HiGHS); otherwise SOCP (Clarabel).
Pairs judged incompatible only when the solver reports infeasibility; every
pair of the final set is re-tested.  Label: numerical.
usage: clique_I.py NPASSES SEED NAME
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys
import time

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_w as IW  # noqa: E402


class Pair:
    def __init__(self, F, G=None):
        self.F = F
        self.G = np.eye(3, dtype=complex) if G is None else G
        self.g = IW.H2h(self.G)
        self.ray = {}
        for x, B in enumerate(F.B):
            for o in range(3):
                self.ray[(x, o)] = B[:, o].conj()
        self.cache = {}
        self.nsolve = 0

    def compatible(self, w1, w2):
        key = (w1, w2) if w1 < w2 else (w2, w1)
        if key in self.cache:
            return self.cache[key]
        m = self.F.m
        common = [x for x in range(m) if w1[x] == w2[x]]
        lines = []
        for x1 in range(m):
            for x2 in range(m):
                if x1 == x2 and w1[x1] == w2[x2]:
                    continue
                r1, r2 = self.ray[(x1, w1[x1])], self.ray[(x2, w2[x2])]
                v = np.conj(np.cross(r1, r2))
                n = np.linalg.norm(v)
                if n < 1e-9:
                    continue
                v = v / n
                lines.append(IW.H2h(np.outer(v, v.conj())))
        self.nsolve += 1
        # fast sufficient test: LP over the lines plus rank-one elements of each
        # common-ray plane (the other two rays of its basis and conj(a x r) for all rays r)
        extra = []
        for x in common:
            a = self.ray[(x, w1[x])]
            for r in self.ray.values():
                v = np.conj(np.cross(a, r))
                n = np.linalg.norm(v)
                if n > 1e-9:
                    v = v / n
                    extra.append(IW.H2h(np.outer(v, v.conj())))
        A = np.array(lines + extra).T
        res = linprog(np.zeros(A.shape[1]), A_eq=A, b_eq=self.g, bounds=(0, None), method='highs')
        if res.status == 0 or not common:
            ok = res.status == 0
        else:
            import cvxpy as cp
            c = cp.Variable(len(lines), nonneg=True)
            expr = np.array(lines).T @ c
            cons = []
            for x in common:
                Rm = self.F.R[(x, w1[x])]
                y = cp.Variable(4)
                expr = expr + Rm @ y
                cons.append(cp.SOC(y[0] + y[1], cp.hstack([2 * y[2], 2 * y[3], y[0] - y[1]])))
            prob = cp.Problem(cp.Minimize(0), cons + [expr == self.g])
            prob.solve(solver=cp.CLARABEL)
            st = prob.status
            ok = st in ('optimal', 'optimal_inaccurate')
            # only a clean infeasibility certificate counts as incompatible
            if st == 'infeasible_inaccurate':
                ok = True
        self.cache[key] = ok
        return ok


def main():
    npass, seed, nm = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    rng = np.random.default_rng(seed)
    t0 = time.time()
    F = IW.Fam(nm)
    P = Pair(F)
    best = []
    for p in range(npass):
        order = rng.permutation(len(F.words))
        S = []
        for i in order:
            w = F.words[i]
            if all(not P.compatible(w, s) for s in S):
                S.append(w)
        if len(S) > len(best):
            best = S
        print('pass', p, 'size', len(S), 'best', len(best), 'solves', P.nsolve, '%.0fs' % (time.time() - t0), flush=True)
    # re-test every pair of the best set without cache
    P2 = Pair(F)
    bad = [(a, b) for i, a in enumerate(best) for b in best[i + 1:] if P2.compatible(a, b)]
    out = {'name': nm, 'm': F.m, 'target': 44 // F.m, 'best_size': len(best), 'words': [list(w) for w in best],
           'retest_compatible_pairs': len(bad), 'passes': npass, 'seed': seed, 'time': round(time.time() - t0, 1),
           'label': 'numerical (LP/SOCP infeasibility), G = I'}
    json.dump(out, open(os.path.join(HERE, 'data', 'clique_' + nm.replace(':', '_').replace('|', '-') + '.json'), 'w'), indent=1)
    print(nm, 'pairwise-incompatible words at G=I:', len(best), 'retest failures', len(bad), 'target', 44 // F.m, flush=True)


if __name__ == '__main__':
    main()
