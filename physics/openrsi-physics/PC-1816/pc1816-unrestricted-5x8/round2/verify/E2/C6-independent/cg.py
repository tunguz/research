#!/usr/bin/env python3
"""Independent Farley column generation at G = I for E57 seven-basis orbits
(own code; uses indep.py for the exact incidence and the HiGHS cutting-plane
cone oracle).  Different from the track's lb7.py in: initial columns (exact
orthogonal special-line frames + line/plane frames), word samples (own
seeds), closed-set B&B pricing returning several columns per round, and the
cone oracle.  The Farley bound sum(mu)/max(1,U) uses U = exact max (or the
B&B open bound if the node cap is hit), so it is valid at every iteration.
Numerical.  Usage: cg.py JOBS.json OUT.jsonl PROCS TL SEED USIZES [NODECAP]"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import itertools
import json
import random
import sys
import time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def initial_E(orb):
    import indep as I
    L, nl = orb.lines, orb.nl
    Es = set()
    orth = [[I.inner(L[i], L[j]) == I.ZERO for j in range(nl)] for i in range(nl)]
    for i in range(nl):
        for j in range(i + 1, nl):
            if not orth[i][j]:
                continue
            third = [k for k in range(j + 1, nl) if orth[i][k] and orth[j][k]]
            for k in third:
                Es.add((1 << i) | (1 << j) | (1 << k))
            # third direction not a special line: use the planes of rays it kills
            v3 = I.cross(tuple(I.zconj(x) for x in L[i]), tuple(I.zconj(x) for x in L[j]))
            if any(I.prop(v3, L[k]) for k in range(nl)):
                continue
            for p, a in enumerate(orb.dr):
                if I.inner(a, v3) == I.ZERO:
                    Es.add((1 << i) | (1 << j) | (1 << (nl + p)))
    for p, a in enumerate(orb.dr):
        for i in range(nl):
            if I.prop(L[i], a):
                Es.add((1 << i) | (1 << (nl + p)))
        for q in range(p + 1, len(orb.dr)):
            if I.inner(a, orb.dr[q]) == I.ZERO:
                Es.add((1 << (nl + p)) | (1 << (nl + q)))
    return [E for E in Es if orb.feasible(E)]


def price_cols(orb, mu, node_cap, kcols=40):
    S0 = [w for w, x in mu.items() if x > 1e-12]
    S = [w for w in S0 if orb.feasible(orb.elig[w])]
    wt = {w: mu[w] for w in S}
    elig = {w: orb.elig[w] for w in S}
    best, bestE = 0.0, None
    visited = set()
    good = []
    nodes = 0
    stack = [elig[w] for w in sorted(S, key=lambda w: wt[w])]
    capped, open_bound = False, 0.0
    while stack:
        E = stack.pop()
        if E in visited:
            continue
        visited.add(E)
        wT = sum(wt[w] for w in S if (elig[w] & E) == E)
        cand = [w for w in S if (elig[w] & E) != E and (elig[w] & E) != 0]
        bound = wT + sum(wt[w] for w in cand)
        if bound <= best + 1e-12:
            continue
        nodes += 1
        if nodes > node_cap:
            capped = True
            open_bound = max(open_bound, bound)
            continue
        if not orb.feasible(E):
            continue
        if wT > best:
            best, bestE = wT, E
        if wT > 1 + 1e-9:
            good.append((wT, E))
        ch = {}
        for w in cand:
            E2 = E & elig[w]
            if E2 not in visited and E2 not in ch:
                ch[E2] = sum(wt[u] for u in S if (elig[u] & E2) == E2)
        for E2 in sorted(ch, key=lambda e: ch[e]):
            stack.append(E2)
    U = max(best, open_bound) if capped else best
    good.sort(key=lambda t: -t[0])
    return U, best, [E for _, E in good[:kcols]], not capped, nodes


def master(cols, Uw):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    pos = {w: i for i, w in enumerate(Uw)}
    A = lil_matrix((len(Uw), len(cols)))
    for j, T in enumerate(cols):
        for w in T:
            A[pos[w], j] = -1.0
    res = linprog(np.ones(len(cols)), A_ub=A.tocsr(), b_ub=-np.ones(len(Uw)), bounds=(0, None), method='highs')
    assert res.status == 0, res.message
    mu = -res.ineqlin.marginals
    return float(res.fun), {w: float(mu[pos[w]]) for w in Uw if mu[pos[w]] > 1e-12}, float(mu.min())


def run(idx, Uw, orb, Einit, thr, tl, node_cap, log):
    t0 = time.time()
    Uset = set(Uw)

    def colT(E):
        return frozenset(w for w in Uw if (orb.elig[w] & E) == E)
    cols = set(frozenset([w]) for w in Uw)
    for E in Einit:
        T = colT(E)
        if T:
            cols.add(T)
    cols = list(cols)
    best_lb, best_cert, status = 0.0, None, 'iter-cap'
    lp = None
    for it in range(1000):
        lp, mu, mumin = master(cols, Uw)
        U, best, Es, exact, nodes = price_cols(orb, mu, node_cap)
        summu = sum(mu.values())
        lb = summu / max(1.0, U)
        if lb > best_lb:
            best_lb = lb
            best_cert = {'sum_mu': summu, 'U': U, 'exact_pricing': exact, 'mu': sorted([w, x] for w, x in mu.items())}
        print(json.dumps({'idx': idx, 'U': len(Uw), 'it': it, 'lp': lp, 'best': best, 'Uup': U, 'exact': exact,
                          'nodes': nodes, 'lb': lb, 'best_lb': best_lb, 'mumin': mumin, 'ncols': len(cols),
                          't': round(time.time() - t0, 1)}), file=log, flush=True)
        if best_lb > thr + 1e-6:
            status = 'lb>thr'
            break
        if exact and best <= 1 + 1e-7:
            status = 'converged'
            best_lb = max(best_lb, lp)
            break
        new = [colT(E) for E in Es]
        new = [T for T in new if T]
        if not new:
            status = 'no-column'
            break
        cols = list(set(cols) | set(new))
        if time.time() - t0 > tl:
            status = 'time-limit'
            break
    return best_lb, lp, status, it + 1, best_cert


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    import indep as I
    idx, thr, tl, seed, usizes, node_cap, logdir = arg
    t = time.time()
    R = I.library()
    B = I.bases_of(R)
    orb = I.Orbit(R, B, idx)
    Einit = initial_E(orb)
    rng = random.Random(seed)
    nw = len(orb.words)
    rec = {'idx': list(idx), 'seed': seed, 'n_init_frames': len(Einit), 'tries': []}
    log = open(os.path.join(logdir, 'cg_%s.log' % '-'.join(map(str, idx))), 'a')
    best = 0.0
    for us in usizes:
        Uw = list(range(nw)) if (us == 0 or us >= nw) else sorted(rng.sample(range(nw), us))
        rem = tl - (time.time() - t)
        if rem < 5:
            break
        lb, lp, status, iters, cert = run(list(idx), Uw, orb, Einit, thr, rem, node_cap, log)
        rec['tries'].append({'usize': len(Uw), 'lb': lb, 'lp': lp, 'status': status, 'iters': iters})
        if lb > best:
            rec['cert'] = cert
        best = max(best, lb)
        if best > thr + 1e-6 or len(Uw) == nw:
            break
    log.close()
    rec['lb'] = best
    rec['verdict'] = 'lb>thr' if best > thr + 1e-6 else 'unresolved'
    rec['oracle'] = orb.stats
    rec['time'] = time.time() - t
    return rec


if __name__ == '__main__':
    jobs = json.load(open(sys.argv[1]))
    out, procs, tl, seed = sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
    usizes = [int(x) for x in sys.argv[6].split(',')]
    node_cap = int(sys.argv[7]) if len(sys.argv) > 7 else 200000
    logdir = os.path.join(HERE, 'logs')
    os.makedirs(logdir, exist_ok=True)
    done = set()
    if os.path.exists(out):
        for l in open(out):
            done.add(tuple(json.loads(l)['idx']))
    todo = [(tuple(i), 6.0, tl, seed, usizes, node_cap, logdir) for i in jobs if tuple(i) not in done]
    print('todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=4) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n')
            f.flush()
            print(n, '%.0fs' % (time.time() - t), r['idx'], 'lb %.4f' % r['lb'], r['verdict'],
                  [(x['usize'], round(x['lb'], 4), x['status'], x['iters']) for x in r['tries']],
                  'frames', r['n_init_frames'], '%.0fs' % r['time'], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)
