#!/usr/bin/env python3
"""Column generation (own code) for the fractional cover over ALL Bob POVMs of
a word set S (default: all words) at fixed G, with exact pricing by
branch-and-bound over the closed-set lattice (LCM order) using the certified
cone test of c8lib.  Reports the restricted LP value, the Farley lower bound
LP/maxprice at each iteration (valid whenever pricing finished), and the
final fractional cover when no column of weight > 1 remains.
usage: cg_full.py CFGFILE NAME STATE(I|W) OUTJSON [RESFILE] [--subset N SEED] [--maxiter K] [--node-limit L]
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8lib as L  # noqa: E402


def lp(cols, n):
    A = np.zeros((n, len(cols)))
    for j, c in enumerate(cols):
        x = c
        while x:
            low = x & -x
            A[low.bit_length() - 1, j] = 1
            x ^= low
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(n), bounds=(0, None), method='highs')
    mu = np.maximum(-res.ineqlin.marginals, 0)
    return res.fun, mu, res.x


def price(M, Es_all, mu, node_limit):
    """max mu(T) over excludable T (closed sets over supp(mu)); exact B&B.
    Returns (best_weight, best_E, nodes, complete)."""
    supp = [i for i in np.argsort(-mu) if mu[i] > 1e-12]
    n = len(supp)
    Es = [Es_all[i] for i in supp]
    w = [float(mu[i]) for i in supp]
    ng = M.ng
    gm = [0] * ng
    for k in range(n):
        e = Es[k]
        while e:
            low = e & -e
            gm[low.bit_length() - 1] |= 1 << k
            e ^= low
    ALLW = (1 << n) - 1

    def clo(E):
        Q = ALLW
        e = E
        while e:
            low = e & -e
            Q &= gm[low.bit_length() - 1]
            e ^= low
        return Q

    def wt(Q):
        s = 0.0
        x = Q
        while x:
            low = x & -x
            s += w[low.bit_length() - 1]
            x ^= low
        return s

    suffix = np.concatenate([np.cumsum(w[::-1])[::-1], [0.0]])
    best = [1.0 + 1e-9, None]
    nodes = [0]
    complete = True
    ALLE = (1 << ng) - 1
    root = clo(ALLE)
    stack = [(root, ALLE, -1, wt(root))]
    while stack:
        P, EP, core, wP = stack.pop()
        if wP > best[0] and P:
            best[0], best[1] = wP, EP
        # children
        kids = []
        for j in range(core + 1, n):
            if (P >> j) & 1:
                continue
            EQ = EP & Es[j]
            if EQ == 0:
                continue
            Q = clo(EQ)
            if (Q ^ P) & ((1 << j) - 1):
                continue
            wQ = wt(Q)
            # bound: Q plus every later compatible word
            ub = wQ
            for k in range(j + 1, n):
                if not (Q >> k) & 1 and (EQ & Es[k]):
                    ub += w[k]
            if ub <= best[0]:
                continue
            nodes[0] += 1
            if nodes[0] > node_limit:
                complete = False
                stack = []
                break
            if M.feasible(EQ):
                kids.append((Q, EQ, j, wQ))
        # explore heavier kids first (pushed last)
        kids.sort(key=lambda t: t[3])
        stack.extend(kids)
    return best[0], best[1], nodes[0], complete


def main():
    args = sys.argv[1:]
    cfgfile, name, state, outp = args[:4]
    resfile = args[4] if len(args) > 4 and not args[4].startswith('--') else None
    sub = None
    maxiter = 400
    node_limit = 3_000_000
    if '--subset' in args:
        k = args.index('--subset'); sub = (int(args[k + 1]), int(args[k + 2]))
    if '--maxiter' in args:
        maxiter = int(args[args.index('--maxiter') + 1])
    if '--node-limit' in args:
        node_limit = int(args[args.index('--node-limit') + 1])
    M = L.Model(L.load_config(cfgfile, name))
    M.set_G(np.eye(3))
    unexc_I = [w for w in range(M.nw) if not M.feasible(M.E[w])]
    if state == 'W':
        R = [json.loads(l) for l in open(resfile)]
        r = [x for x in R if x['name'] == name][0]
        G = np.array([[complex(*z) for z in row] for row in r['W_G']])
        M.set_G(G)
    if sub:
        rng = np.random.default_rng(sub[1])
        others = [w for w in range(M.nw) if w not in unexc_I]
        S = sorted(set(unexc_I + [int(x) for x in rng.choice(others, size=max(0, sub[0] - len(unexc_I)), replace=False)]))
    else:
        S = list(range(M.nw))
    n = len(S)
    unexc = [i for i, w in enumerate(S) if not M.feasible(M.E[w])]
    rec = {'name': name, 'state': state, 'm': M.m, 'n_words': n, 'subset': sub, 'unexcludable_in_S': unexc,
           'special_lines': M.nl, 'distinct_rays': len(M.rays), 'hist': []}
    if unexc:
        rec['verdict'] = 'some word not excludable at this G'
        json.dump(rec, open(outp, 'w'), indent=1)
        print(rec, flush=True)
        return
    Es_all = [M.E[w] for w in S]
    cols = [1 << i for i in range(n)]
    # seed columns: maximal closed excludable sets of random 30-word subsets
    # (each found generator set E is feasible, so its closure over S is a
    # valid column at this G)
    nseed = int(args[args.index('--seed-subsets') + 1]) if '--seed-subsets' in args else 8
    seedE = set()
    for sd in range(nseed):
        rng = np.random.default_rng(1000 + sd)
        T = sorted(int(x) for x in rng.choice(n, size=min(30, n), replace=False))
        sets, _ = L.closed_feasible_sets(M, [S[i] for i in T])
        for Pset, E in sets:
            seedE.add(E)
    seen = set(cols)
    for E in seedE:
        col = 0
        for i in range(n):
            if (Es_all[i] & E) == E:
                col |= 1 << i
        if col not in seen:
            seen.add(col)
            cols.append(col)
    # keep maximal columns only
    cs = sorted(set(cols), key=lambda c: -bin(c).count('1'))
    maxi = []
    for c in cs:
        if not any((c & d) == c for d in maxi):
            maxi.append(c)
    cols = maxi
    rec['seed_columns'] = len(cols)
    print(name, 'seed columns', len(cols), 'solves', M.stats['solves'], flush=True)
    best_lb = 0.0
    t0 = time.time()
    done = False
    for it in range(maxiter):
        val, mu, x = lp(cols, n)
        pw, pE, nodes, complete = price(M, Es_all, mu, node_limit)
        if complete:
            farley = val / max(pw, 1.0)
            best_lb = max(best_lb, farley)
        h = {'iter': it, 'lp': val, 'price': pw, 'pricing_complete': complete, 'nodes': nodes,
             'best_lb': best_lb, 'solves': M.stats['solves'], 'time': round(time.time() - t0, 1)}
        rec['hist'].append(h)
        print(name, h, flush=True)
        if pE is None:
            if complete:
                done = True
            break
        # column = closure over all of S
        col = 0
        for i in range(n):
            if (Es_all[i] & pE) == pE:
                col |= 1 << i
        cols.append(col)
        rec['lp_restricted'] = val
        rec['best_lb'] = best_lb
        rec['ncols'] = len(cols)
        if it % 5 == 0:
            json.dump(rec, open(outp, 'w'), indent=1)
    rec['lp_restricted'] = val
    rec['complete'] = done
    rec['best_lb'] = best_lb
    rec['ncols'] = len(cols)
    rec['stats'] = dict(M.stats)
    if done:
        rec['fractional_cover'] = val
        # integer cover from generated columns (upper bound on settings at this G)
        try:
            from scipy.optimize import milp, LinearConstraint, Bounds
            A = np.zeros((n, len(cols)))
            for j, c in enumerate(cols):
                for i in range(n):
                    if (c >> i) & 1:
                        A[i, j] = 1
            r2 = milp(np.ones(len(cols)), constraints=LinearConstraint(A, lb=np.ones(n)), integrality=np.ones(len(cols)),
                      bounds=Bounds(0, 1), options={'time_limit': 60})
            if r2.x is not None:
                rec['int_upper_from_cols'] = int(round(r2.fun))
                rec['int_sizes'] = sorted([bin(cols[j]).count('1') for j in range(len(cols)) if r2.x[j] > 0.5], reverse=True)
        except Exception as e:
            rec['milp_error'] = repr(e)
    json.dump(rec, open(outp, 'w'), indent=1)
    print('FINAL', name, state, 'complete', done, 'lp', val, 'best_lb', best_lb, rec.get('int_upper_from_cols'), flush=True)


if __name__ == '__main__':
    main()
