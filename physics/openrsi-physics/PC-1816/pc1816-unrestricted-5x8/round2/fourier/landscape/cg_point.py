#!/usr/bin/env python3
"""All-POVM fractional cover at a fixed marginal G (column generation with
best-first pricing over closed generator sets, Farley bounds, stabiliser
symmetrisation, multiple columns per round).  Numerical (Clarabel, HiGHS).

lower bound: Farley  sum(mu)/max(1,U)  (valid at every iteration, U = upper
bound on max_T mu(T) over T feasible at G from the B&B); when pricing is
exact and finds nothing above 1 the restricted LP value is the fractional
cover.  Integer upper bound: MILP over the generated columns (each column is
a closed set feasible at G, so this is a genuine cover at G)."""
import heapq, json, os, sys, time
import numpy as np
from fl_common import *
from scipy.optimize import linprog
from scipy import sparse


def lp_cover(cols_bool):
    A = sparse.csr_matrix(np.array(cols_bool, dtype=float).T)     # NW x ncols
    n = A.shape[1]
    res = linprog(np.ones(n), A_ub=-A, b_ub=-np.ones(NW), bounds=(0, None), method='highs')
    mu = np.maximum(-res.ineqlin.marginals, 0)
    return res.fun, mu, res.x


def milp_cover(cols_bool, time_limit=60):
    from scipy.optimize import milp, LinearConstraint, Bounds
    A = sparse.csr_matrix(np.array(cols_bool, dtype=float).T)
    n = A.shape[1]
    res = milp(np.ones(n), constraints=LinearConstraint(A, lb=np.ones(NW), ub=np.inf), integrality=np.ones(n),
               bounds=Bounds(0, 1), options={'time_limit': time_limit, 'disp': False})
    if res.x is None:
        return None, None, None
    sel = [j for j in range(n) if res.x[j] > 0.5]
    lb = getattr(res, 'mip_dual_bound', None)
    return len(sel), sel, lb


def greedy_dives(S, mu, fc, ndives=12, rng=None, thr=1.0):
    """Heuristic pricing: greedy closure dives in (perturbed) mu order."""
    rng = rng or np.random.default_rng(0)
    words = np.array([int(i) for i in np.nonzero(mu > 1e-9)[0]])
    muw = mu[words]
    EL = S.elig_bool[words]
    found = {}
    best = 0.0
    allE = (1 << S.ng) - 1
    for d in range(ndives):
        key = muw * (1.0 + (0.0 if d == 0 else 0.6) * rng.random(len(words)))
        order = np.argsort(-key)
        E = allE
        for q in order:
            E2 = E & S.elig_word[int(words[q])]
            if E2 == E or E2 == 0:
                continue
            if fc.feasible(E2):
                E = E2
        if E == allE:
            continue
        idx = [g for g in range(S.ng) if (E >> g) & 1]
        wsum = float(muw[EL[:, idx].all(axis=1)].sum())
        best = max(best, wsum)
        if wsum > thr + 1e-7:
            found[E] = wsum
    return best, found


def price(S, mu, fc, node_budget, want=40, thr=1.0):
    """Best-first B&B over closed feasible generator sets E maximising mu(T(E)).
    Node bound = mu(closure) + mu(candidate words), candidates inherited from
    the parent's feasible extensions (valid upper bound).
    Returns (best, found{E: weight>thr}, U, nodes, exact)."""
    words = np.array([int(i) for i in np.argsort(-mu) if mu[i] > 1e-9])
    n = len(words)
    muw = mu[words]
    EL = S.elig_bool[words]                 # n x ng bool
    eligi = [S.elig_word[int(w)] for w in words]
    best = 0.0
    found = {}
    allE = (1 << S.ng) - 1
    heap = [(-float(muw.sum()), 0, 0.0, allE, np.zeros(n, dtype=bool), np.ones(n, dtype=bool))]
    seen = set()
    nodes = 0
    cnt = 0
    while heap:
        negb, _, wT, E, inT, comp = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            return best, found, best, nodes, True
        if len(found) >= want:
            return best, found, max(best, b), nodes, False
        nodes += 1
        if nodes > node_budget:
            return best, found, max(best, b), nodes, False
        cand = np.nonzero(comp & ~inT)[0]
        feas = np.zeros(n, dtype=bool)
        kids = []
        for q in cand:
            E2 = E & eligi[q]
            if E2 == 0:
                continue
            if E2 in seen:
                if fc.cache.get(E2):
                    feas[q] = True
                continue
            seen.add(E2)
            if not fc.feasible(E2):
                continue
            feas[q] = True
            kids.append(E2)
        for E2 in kids:
            idx = [g for g in range(S.ng) if (E2 >> g) & 1]
            sub = EL[:, idx]
            full = sub.all(axis=1)
            anyv = sub.any(axis=1)
            wsum = float(muw[full].sum())
            comp2 = feas & anyv & ~full
            rest = float(muw[comp2].sum())
            if wsum > best:
                best = wsum
            if wsum > thr + 1e-7:
                found[E2] = wsum
            b2 = wsum + rest
            if b2 > best + 1e-12:
                cnt += 1
                heapq.heappush(heap, (-b2, cnt, wsum, E2, full, comp2))
    return best, found, best, nodes, True


def run_point(S, G, label, minutes=20, node_budget=4000, pool=None, log=None, want=40, tol=1e-7, verbose=True,
              ndives=16):
    G = np.asarray(G, dtype=complex)
    G = G / np.trace(G).real
    stab = S.stabilizer(G, tol=1e-7)
    fc = FastCone(S, 3 * G, tol=tol)
    t0 = time.time()
    unexc = [w for w in range(NW) if not fc.feasible(S.elig_word[w])]
    res = {'label': label, 'G': [[[float(z.real), float(z.imag)] for z in row] for row in G],
           'eig': np.linalg.eigvalsh(G).tolist(), 'stab': len(stab), 'unexcludable': len(unexc), 'tol': tol}
    if unexc:
        res['verdict'] = 'G not in W (some word unexcludable)'
        return res, []
    cols = {}
    colbool = []
    def add_col(E):
        T = S.closure(E)
        if T not in cols:
            cols[T] = E
            colbool.append(bits_to_bool(T))
    for w in range(NW):
        add_col(S.elig_word[w])
    if pool:
        npool = 0
        for T in pool:
            E = S.elig(T)
            if E and fc.feasible(E):
                for s in stab:
                    add_col(S.perm_gens(E, s['gen_perm']))
                npool += 1
        res['pool_feasible'] = npool
    best_lb = 0.0
    hist = []
    complete = False
    rng = np.random.default_rng(1)
    val = None
    it = 0
    for it in range(100000):
        A = sparse.csr_matrix(np.array(colbool, dtype=float).T)
        r = linprog(np.ones(A.shape[1]), A_ub=-A, b_ub=-np.ones(NW), bounds=(0, None), method='highs')
        val = r.fun
        mu = np.maximum(-r.ineqlin.marginals, 0)
        hb, found = greedy_dives(S, mu, fc, ndives=ndives, rng=rng)
        exact, U, nodes = False, float(mu.sum()), 0
        best = hb
        if not found:
            best, found, U, nodes, exact = price(S, mu, fc, node_budget, want=want)
            best = max(best, hb)
        lb = float(mu.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'lp': float(val), 'price_best': float(best), 'U': float(U), 'exact': exact, 'farley': lb,
               'best_lb': best_lb, 'ncols': len(cols), 'nfound': len(found), 'nodes': nodes, 'sdp': fc.nsdp,
               't': round(time.time() - t0, 1)}
        hist.append(rec)
        if log:
            print(json.dumps(rec), file=log, flush=True)
        if verbose:
            print(label, json.dumps(rec), flush=True)
        if exact and best <= 1 + 1e-7:
            complete = True
            best_lb = max(best_lb, float(val))
            break
        if not found:
            stall = locals().get('stall', 0) + 1
            if stall >= 2:
                break
        else:
            stall = 0
        for E in found:
            for s in stab:
                add_col(S.perm_gens(E, s['gen_perm']))
        if time.time() - t0 > minutes * 60:
            break
    Tl = list(cols.keys())
    # keep columns with positive LP value or large size for the MILP
    k, sel, _ = milp_cover(colbool, time_limit=90)
    res['mu_support'] = [[int(w), float(mu[w])] for w in np.nonzero(mu > 1e-9)[0]]
    res.update({'lp_final': float(val), 'complete': complete, 'best_lb': best_lb, 'iters': it + 1, 'ncols': len(cols),
                'int_upper': k, 'int_sizes': None if sel is None else sorted((popcount(Tl[j]) for j in sel), reverse=True),
                'int_cols': None if sel is None else [S.gen_list(cols[Tl[j]]) for j in sel],
                'time': round(time.time() - t0, 1), 'nsdp': fc.nsdp, 'hist_last': hist[-3:]})
    # return only nondominated large columns for the pool
    big = sorted(Tl, key=lambda T: -popcount(T))[:3000]
    return res, [(T, cols[T]) for T in big]


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('--G', help='json file with list of points {label, G}')
    ap.add_argument('--out', required=True)
    ap.add_argument('--minutes', type=float, default=20)
    ap.add_argument('--budget', type=int, default=4000)
    ap.add_argument('--pool', default=None)
    ap.add_argument('--colsdir', default='cols')
    ap.add_argument('--only', default=None)
    args = ap.parse_args()
    S = Setup()
    pts = json.load(open(args.G))
    if args.only:
        keep = set(args.only.split(','))
        pts = [p for p in pts if p['label'] in keep]
    pool = None
    if args.pool and os.path.exists(args.pool):
        d = np.load(args.pool)
        pool = [bool_to_bits(np.unpackbits(r)[:NW].astype(bool)) for r in d['packed']]
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            done.add(json.loads(line)['label'])
    os.makedirs(args.colsdir, exist_ok=True)
    for p in pts:
        if p['label'] in done:
            continue
        G = np.array([[complex(*z) for z in row] for row in p['G']])
        with open(os.path.join(args.colsdir, 'cg_%s.log' % p['label']), 'w') as log:
            res, cols = run_point(S, G, p['label'], args.minutes, args.budget, pool, log)
        with open(args.out, 'a') as f:
            f.write(json.dumps(res) + '\n')
        if cols:
            packed = np.array([np.packbits(bits_to_bool(T)) for T, E in cols])
            np.savez_compressed(os.path.join(args.colsdir, 'cols_%s.npz' % p['label']), packed=packed)
        print('DONE', p['label'], {k: res.get(k) for k in ('stab', 'lp_final', 'complete', 'best_lb', 'int_upper', 'int_sizes', 'time')}, flush=True)


if __name__ == '__main__':
    main()
