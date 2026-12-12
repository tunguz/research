#!/usr/bin/env python3
"""Max-weight check v2 (verifier N3): pairwise compatibility + clique B&B.
Same logic as clique_bb.py, with a sharper feasibility classifier for a word
set T at G = I (v1 used a separating-functional margin that often failed on
clearly infeasible sets and counted them as 'ambiguous'):
  1. line-only LP (HiGHS) feasible with residual < 1e-9           -> feasible
  2. LP with a polyhedral OUTER approximation of each PSD(a^perp)
     (60 tangent planes): min L1 residual > 1e-6                     -> infeasible
     (outer approximation = relaxation, so this is a valid verdict)
  3. SDP residual min ||sum - I||_F with true PSD blocks (Clarabel):
     < 1e-7 feasible, > 1e-5 infeasible, otherwise ambiguous.
Ambiguous pairs/sets are treated as compatible/feasible (keeps the bound valid).
NUMERICAL.  Usage: clique_bb2.py mu.json out.json [nproc]
"""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import warnings
warnings.filterwarnings('ignore')
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import geom  # noqa: E402
from milp_price import Pricer, hv, fib_sphere, exact_feasible  # noqa: E402

IV = hv(np.eye(3))
_C = _P = _DIRS = None


def init():
    global _C, _P, _DIRS
    _C = geom.Config([10, 11, 12, 14, 16, 19])
    _P = Pricer(_C, 8)
    _DIRS = fib_sphere(60)


def gens(P, T):
    Ls = [g for g in range(P.nl) if all(w in P.hitL[g] for w in T)]
    Ps = [a for a in range(P.nd) if all(w in P.hitP[a] for w in T)]
    return Ls, Ps


def classify(T):
    C, P = _C, _P
    Ls, Ps = gens(P, T)
    if not Ls and not Ps:
        return 'infeas', 'empty'
    if Ls:
        A = P.Lv[:, Ls]
        lp = linprog(np.zeros(len(Ls)), A_eq=A, b_eq=IV, bounds=[(0, None)] * len(Ls), method='highs')
        if lp.status == 0 and np.linalg.norm(A @ lp.x - IV) < 1e-9:
            return 'feas', 'lines'
    # outer-approximation LP: vars c (nl), 4 per plane, slacks s+ s- (9 each)
    nl, npl = len(Ls), len(Ps)
    nv = nl + 4 * npl + 18
    Aeq = np.zeros((9, nv))
    if nl:
        Aeq[:, :nl] = P.Lv[:, Ls]
    for q, a in enumerate(Ps):
        Aeq[:, nl + 4 * q: nl + 4 * q + 4] = P.Pc[a]
    Aeq[:, nl + 4 * npl: nl + 4 * npl + 9] = np.eye(9)
    Aeq[:, nl + 4 * npl + 9:] = -np.eye(9)
    rows = []
    for q in range(npl):
        o = nl + 4 * q
        for n in _DIRS:
            r = np.zeros(nv)
            r[o], r[o + 1], r[o + 2], r[o + 3] = -(1 - n[0]), -(1 + n[0]), 2 * n[1], 2 * n[2]
            rows.append(r)
    Aub = np.array(rows) if rows else None
    bub = np.zeros(len(rows)) if rows else None
    cobj = np.zeros(nv)
    cobj[nl + 4 * npl:] = 1
    bnds = [(0, None)] * nl + [(0, None), (0, None), (None, None), (None, None)] * npl + [(0, None)] * 18
    lp = linprog(cobj, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=IV, bounds=bnds, method='highs')
    if lp.status == 0 and lp.fun > 1e-6:
        return 'infeas', 'outerLP %.3g' % lp.fun
    if not Ps:
        return ('feas' if lp.status == 0 and lp.fun < 1e-9 else 'amb'), 'lines-only resid'
    ex = exact_feasible(C, P, T)
    if ex['resid'] < 1e-7:
        return 'feas', 'sdp %.3g' % ex['resid']
    if ex['resid'] > 1e-5:
        return 'infeas', 'sdp %.3g' % ex['resid']
    return 'amb', 'sdp %.3g' % ex['resid']


def classify_many(Ts):
    return [classify(T) for T in Ts]


if __name__ == '__main__':
    from multiprocessing import get_context
    mup, outp = sys.argv[1], sys.argv[2]
    nproc = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    tol = 1e-6
    d = json.load(open(mup))
    mu = np.array(d['final_mu'] if 'final_mu' in d else d['mu'])
    init()
    C = _C
    supp = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-12]
    n = len(supp)
    t0 = time.time()
    jobs = [[supp[i]] for i in range(n)] + [[supp[i], supp[j]] for i, j in itertools.combinations(range(n), 2)]
    chunks = [jobs[k::nproc * 8] for k in range(nproc * 8)]
    with get_context('spawn').Pool(nproc, initializer=init) as pool:
        outs = pool.map(classify_many, chunks)
    res = {}
    for ch, o in zip(chunks, outs):
        for T, r in zip(ch, o):
            res[tuple(T)] = r
    single = {s: sum(1 for i in range(n) if res[(supp[i],)][0] == s) for s in ('feas', 'infeas', 'amb')}
    comp = np.zeros((n, n), bool)
    stats = {'feas': 0, 'infeas': 0, 'amb': 0}
    for i, j in itertools.combinations(range(n), 2):
        st = res[(supp[i], supp[j])][0]
        stats[st] += 1
        comp[i, j] = comp[j, i] = (st != 'infeas')
    tpairs = time.time() - t0
    json.dump({'supp': supp, 'pairs': [[a, b, res[(a, b)][0], res[(a, b)][1]] for (a, b) in
                                       [(supp[i], supp[j]) for i, j in itertools.combinations(range(n), 2)]],
               'single': [[supp[i], res[(supp[i],)][0], res[(supp[i],)][1]] for i in range(n)]},
              open(outp.replace('.json', '_pairs.json'), 'w'))
    print(json.dumps({'n': n, 'pair_stats': stats, 'single': single, 't': round(tpairs, 1)}), flush=True)
    w = mu[supp]
    best = {'w': 0.0, 'T': []}
    over = []
    nodes = [0]
    feas_cache = {}
    amb_sets = []

    def feasible(S):
        key = tuple(sorted(S))
        if key not in feas_cache:
            st, info = classify([supp[k] for k in key])
            feas_cache[key] = (st != 'infeas')
            if st == 'amb':
                amb_sets.append([[supp[k] for k in key], info])
        return feas_cache[key]

    def color_bound(cands):
        classes = []
        for k in cands:
            for cl in classes:
                if not any(comp[k, q] for q in cl):
                    cl.append(k)
                    break
            else:
                classes.append([k])
        return sum(max(w[q] for q in cl) for cl in classes)

    def dfs(cur, curw, cands):
        nodes[0] += 1
        if curw > best['w'] + 1e-12:
            best['w'] = curw
            best['T'] = [int(supp[k]) for k in cur]
        if curw > 1 + tol:
            over.append(([int(supp[k]) for k in cur], float(curw)))
            return
        if not cands or curw + sum(w[k] for k in cands) <= 1 + tol or curw + color_bound(cands) <= 1 + tol:
            return
        for idx, k in enumerate(cands):
            newc = [q for q in cands[idx + 1:] if comp[k, q]]
            S = cur + [k]
            if len(S) >= 3 and not feasible(S):
                continue
            dfs(S, curw + w[k], newc)
            if len(over) > 50:
                return

    dfs([], 0.0, list(range(n)))
    amb_pairs = [[supp[i], supp[j], res[(supp[i], supp[j])][1], float(w[i] + w[j])]
                 for i, j in itertools.combinations(range(n), 2) if res[(supp[i], supp[j])][0] == 'amb']
    out = {'n_support': n, 'pair_stats': stats, 'pairs_time': round(tpairs, 1), 'single_status': single,
           'max_weight_pairwise_compatible_feasible_set_found': float(best['w']), 'best_T': best['T'],
           'best_T_words': [list(C.words[i]) for i in best['T']],
           'heavier_than_1_found': bool(over), 'over_examples': over[:20],
           'over_examples_words': [[list(C.words[i]) for i in T] for T, _ in over[:20]],
           'ambiguous_pairs': amb_pairs[:50], 'n_ambiguous_pairs': len(amb_pairs), 'ambiguous_sets': amb_sets[:20],
           'nodes': nodes[0], 'conic_tests_sets': len(feas_cache), 'time': round(time.time() - t0, 1),
           'tol': tol, 'label': 'numerical', 'note': 'ambiguous pairs/sets treated as compatible/feasible'}
    json.dump(out, open(outp, 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('ambiguous_pairs', 'ambiguous_sets')}))
