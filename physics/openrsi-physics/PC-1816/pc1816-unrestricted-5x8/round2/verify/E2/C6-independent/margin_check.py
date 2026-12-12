#!/usr/bin/env python3
"""Robustness of the pairwise 'not co-excludable' decisions behind the
hard-orbit re-pricing (pass-2 stored duals).  For every pair judged
incompatible: (a) HiGHS LP, min L1 norm of the residual I - (generators)
with plane blocks relaxed to a 200-direction polyhedral OUTER approximation
(so the value is a lower bound on the true L1 distance); (b) on a random
sample, Frobenius distance by an SOCP solved with cvxpy+SCS (different
solver).  Numerical."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import sys, json, itertools, random, time
import numpy as np
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep as I
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'
N = 200
gold = np.pi * (3 - np.sqrt(5))
DIRS = []
for k in range(N):
    z = 1 - 2 * (k + 0.5) / N
    r = np.sqrt(1 - z * z)
    DIRS.append(np.array([r * np.cos(gold * k), r * np.sin(gold * k), z]))
CUTS = [I.cut_row(I.bloch_u(n)) for n in DIRS]


def l1_margin(o, E):
    Ls = [g for g in range(o.nl) if (E >> g) & 1]
    Ps = [g - o.nl for g in range(o.nl, o.ng) if (E >> g) & 1]
    nL, nP = len(Ls), len(Ps)
    nv = nL + 4 * nP + 18
    Aeq = np.zeros((9, nv))
    for q, g in enumerate(Ls):
        Aeq[:, q] = o.Lh[g]
    for q, p in enumerate(Ps):
        Aeq[:, nL + 4 * q: nL + 4 * q + 4] = o.Pmap[p]
    Aeq[:, nL + 4 * nP: nL + 4 * nP + 9] = np.eye(9)
    Aeq[:, nL + 4 * nP + 9:] = -np.eye(9)
    c = np.zeros(nv); c[nL + 4 * nP:] = 1.0
    rows = []
    for q in range(nP):
        for cr in CUTS:
            row = np.zeros(nv); row[nL + 4 * q: nL + 4 * q + 4] = -cr
            rows.append(row)
    bounds = [(0, None)] * nL + [(None, None)] * (4 * nP) + [(0, None)] * 18
    res = linprog(c, A_ub=np.array(rows) if rows else None, b_ub=np.zeros(len(rows)) if rows else None,
                  A_eq=Aeq, b_eq=o.gvec, bounds=bounds, method='highs')
    return float(res.fun) if res.status == 0 else None


def scs_dist(o, E):
    import cvxpy as cp
    Ls = [g for g in range(o.nl) if (E >> g) & 1]
    Ps = [g - o.nl for g in range(o.nl, o.ng) if (E >> g) & 1]
    lines = [I.tocplx(o.lines[g]) for g in Ls]
    expr = 0
    cons = []
    if lines:
        cvar = cp.Variable(len(lines), nonneg=True)
        expr = expr + sum(cvar[k] * np.outer(v, v.conj()) for k, v in enumerate(lines))
    for p in Ps:
        a = I.tocplx(o.dr[p])
        _, _, Vh = np.linalg.svd(a.conj().reshape(1, 3))
        Bm = Vh[1:].conj().T
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        expr = expr + Bm @ X @ Bm.conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(np.eye(3) - expr, 'fro')), cons)
    prob.solve(solver='SCS', eps=1e-9, max_iters=200000)
    return float(prob.value), prob.status


if __name__ == '__main__':
    R = I.library(); B = I.bases_of(R)
    out = []
    rng = random.Random(5)
    for l in open(SRC + 'lb7_pass2.jsonl'):
        r = json.loads(l)
        t = time.time()
        o = I.Orbit(R, B, r['idx'])
        S = sorted(int(w) for w, x in r['best_mu']['mu'] if x > 0)
        inc, margins = [], []
        for a, b in itertools.combinations(S, 2):
            E = o.elig[a] & o.elig[b]
            if not o.feasible(E):
                inc.append((a, b, E))
                margins.append(l1_margin(o, E))
        bad = [i for i, m in enumerate(margins) if m is None or m < 1e-6]
        samp = rng.sample(range(len(inc)), min(60, len(inc)))
        sd = [scs_dist(o, inc[i][2]) for i in samp]
        rec = {'idx': r['idx'], 'incompatible_pairs': len(inc), 'min_l1_margin_outer_lp': min(m for m in margins if m is not None),
               'pairs_with_margin_below_1e-6_or_failed': len(bad), 'scs_sample': len(sd),
               'scs_min_frobenius_distance': min(d for d, _ in sd), 'scs_statuses': sorted(set(s for _, s in sd)),
               'time': time.time() - t}
        print(rec, flush=True)
        out.append(rec)
    json.dump(out, open(os.path.join(HERE, 'margin_check.json'), 'w'), indent=1)
