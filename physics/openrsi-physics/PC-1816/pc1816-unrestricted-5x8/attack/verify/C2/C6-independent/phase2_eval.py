#!/usr/bin/env python3
"""Phase 2: per orbit representative (own exact masks):
  * exact LP-dual lower bound on the minimum number of projective Bob bases
    (conservative family incl. all free triples).  The dual LP
        max sum_w y_w  s.t.  sum_{w in M} y_w <= 1 (every maximal mask M), y >= 0
    is solved with Clarabel (cvxpy); y is floored to integers n_w = floor(1e9 y_w)
    and rescaled by sigma = max_M sum_{w in M} n_w, all in exact integer
    arithmetic.  Then min cover >= ceil(sum n / sigma).
  * exact lower bound on survivors after any 6 projective bases:
        uncovered weight >= sum n - 6 sigma, so #survivors >= min{k : top-k weights >= that}
    (with optional capped LPs y <= t to spread the weight).
  * CaDiCaL SAT where the LP bounds do not settle the claim:
      - 'cover<=k' infeasibility (k = required - 1),
      - realizable 9-cover search for the claimed 9-orbits (exact verification),
      - 'exists 6 bases leaving <= 9 words' infeasibility.
One JSON line per orbit."""
import argparse
import json
import os
import sys
import time
import warnings
from multiprocessing import Pool

import numpy as np

warnings.filterwarnings('ignore')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c6_check import build_library, config_masks, maximal, bitlist, TRACK, HERE  # noqa

RAYS, BASES = build_library()
SCALE = 10 ** 9


def dense(masks, nw):
    nbytes = (nw + 7) // 8
    M = np.zeros((len(masks), nw), dtype=bool)
    for i, m in enumerate(masks):
        b = np.frombuffer(m.to_bytes(nbytes, 'little'), dtype=np.uint8)
        M[i] = np.unpackbits(b, bitorder='little')[:nw].astype(bool)
    return M


def lp_dual(M, cap=None):
    import cvxpy as cp
    import scipy.sparse as sp
    nw = M.shape[1]
    A = sp.csr_matrix(M.astype(float))
    y = cp.Variable(nw, nonneg=True)
    cons = [A @ y <= 1, y <= (1.0 if cap is None else cap)]
    prob = cp.Problem(cp.Maximize(cp.sum(y)), cons)
    prob.solve(solver=cp.CLARABEL)
    if y.value is None:
        return None
    return np.clip(np.asarray(y.value).ravel(), 0, None)


def certify(M, y):
    """Exact: integer weights n, sigma = max mask weight, S = total."""
    n = np.floor(y * SCALE).astype(np.int64)
    n[n < 0] = 0
    sums = M.astype(np.int64) @ n
    sigma = int(sums.max())
    S = int(n.sum())
    return n, S, sigma


def surv_bound(n, S, sigma, k=6):
    T = S - k * sigma
    if T <= 0:
        return 0
    c = np.cumsum(np.sort(n)[::-1])
    idx = int(np.searchsorted(c, T, side='left'))   # first index with c >= T
    return idx + 1 if idx < len(c) else None        # None: cannot reach (impossible)


def sat_cover(masks, nw, k, budget):
    """Is there a cover of all nw words by <= k masks?  True/False/None(unknown)."""
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    n = len(masks)
    cont = [[] for _ in range(nw)]
    for j, m in enumerate(masks):
        for b in bitlist(m):
            cont[b].append(j + 1)
    if any(not c for c in cont):
        return False, None
    card = CardEnc.atmost(list(range(1, n + 1)), bound=k, top_id=n, encoding=EncType.seqcounter)
    with Solver(name='cadical195', bootstrap_with=card.clauses) as s:
        for c in cont:
            s.add_clause(c)
        if budget:
            s.conf_budget(budget)
            r = s.solve_limited()
        else:
            r = s.solve()
        if r is True:
            mod = s.get_model()
            chosen = [j for j in range(n) if mod[j] > 0]
            return True, chosen
        return r, None


def sat_surv(masks, nw, k, maxsurv, budget):
    """Exists <= k masks leaving <= maxsurv words uncovered?"""
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    n = len(masks)
    cont = [[] for _ in range(nw)]
    for j, m in enumerate(masks):
        for b in bitlist(m):
            cont[b].append(j + 1)
    uvar = [n + 1 + w for w in range(nw)]
    top = n + nw
    c1 = CardEnc.atmost(list(range(1, n + 1)), bound=k, top_id=top, encoding=EncType.seqcounter)
    top = max(top, c1.nv)
    c2 = CardEnc.atmost(uvar, bound=maxsurv, top_id=top, encoding=EncType.seqcounter)
    with Solver(name='cadical195', bootstrap_with=c1.clauses + c2.clauses) as s:
        for w in range(nw):
            s.add_clause([uvar[w]] + cont[w])
        if budget:
            s.conf_budget(budget)
            r = s.solve_limited()
        else:
            r = s.solve()
        if r is True:
            mod = s.get_model()
            chosen = [j for j in range(n) if mod[j] > 0]
            cov = 0
            for j in chosen:
                cov |= masks[j]
            return True, (chosen, nw - cov.bit_count())
        return r, None


def evaluate(args):
    conf, claim, budget = args
    t0 = time.time()
    real, free, nw, st = config_masks(RAYS, BASES, conf)
    allm = maximal(real | free)
    realm = maximal(real)
    ALL = (1 << nw) - 1
    rec = {'idx': list(conf), 'nw': nw, 'nmax_all': len(allm), 'nmax_real': len(realm),
           'nreal_raw': len(real), 'nfree_raw': len(free), **st}
    union = 0
    for m in allm:
        union |= m
    rec['uncoverable_words'] = nw - union.bit_count()
    M = dense(allm, nw)
    rec['maxmask'] = int(M.sum(axis=1).max())
    # ---- LP-dual lower bound (exact certificate)
    y = lp_dual(M)
    n, S, sigma = certify(M, y)
    rec['lp_float'] = float(y.sum())
    rec['cert_S'] = S; rec['cert_sigma'] = sigma
    lb = -(-S // sigma)
    rec['lb_cover_lp'] = lb
    required = 9 if claim['min_cons'] == 9 else 11
    rec['required_lb'] = required
    rec['lb_cover'] = lb
    rec['lb_method'] = 'lp-cert'
    if lb < required:
        r, _ = sat_cover(allm, nw, required - 1, budget)
        rec['sat_cover_le_%d' % (required - 1)] = r
        if r is False:
            rec['lb_cover'] = required; rec['lb_method'] = 'lp-cert+sat'
    # ---- realizable cover for the claimed 9-orbits
    if claim['min_cons'] == 9:
        r, ch = sat_cover(realm, nw, 9, budget)
        rec['sat_real_cover_9'] = r
        if r:
            cov = 0
            for j in ch:
                cov |= realm[j]
            rec['real_cover_size'] = len(ch)
            rec['real_cover_verified'] = (cov == ALL)
    # ---- survivors after 6 bases
    sb = surv_bound(n, S, sigma)
    rec['surv_lb_uncapped'] = sb
    best = sb or 0
    caps_tried = []
    if best < 10:
        for cap in (0.5, 1 / 3, 0.25, 1 / 6, 0.125, 0.1, 1 / 12):
            yc = lp_dual(M, cap)
            if yc is None:
                continue
            nc, Sc, sc = certify(M, yc)
            b = surv_bound(nc, Sc, sc) or 0
            caps_tried.append([cap, b])
            best = max(best, b)
            if best >= 10:
                break
    rec['surv_caps'] = caps_tried
    rec['surv_lb'] = best
    rec['surv_method'] = 'lp-cert'
    if best < 10:
        r, info = sat_surv(allm, nw, 6, 9, budget)
        rec['sat_surv_le9'] = r
        if r is False:
            rec['surv_lb'] = 10; rec['surv_method'] = 'sat'
        elif r is True:
            rec['surv_counterexample'] = info[1]
    # tightness for orbits claimed to have exactly 10 survivors
    if claim.get('surv6_cons') == 10:
        r, info = sat_surv(allm, nw, 6, 10, budget)
        rec['sat_surv_le10'] = r
        if r:
            rec['surv10_witness_uncovered'] = info[1]
    rec['claim'] = {k: claim.get(k) for k in ('min_cons', 'min_real', 'lp_cons', 'nmax', 'surv6_cons')}
    rec['time'] = time.time() - t0
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--budget', type=int, default=3000000)
    ap.add_argument('--out', default=os.path.join(HERE, 'phase2_eval.jsonl'))
    ap.add_argument('--only', default='')
    a = ap.parse_args()
    claims = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(os.path.join(TRACK, 'e57_six.jsonl'))}
    reps = [tuple(r) for r in json.load(open(os.path.join(TRACK, 'e57_six_reps.json')))['reps']]
    if a.only:
        reps = [tuple(int(t) for t in s.split('-')) for s in a.only.split(',')]
    done = set()
    if os.path.exists(a.out):
        for l in open(a.out):
            done.add(tuple(json.loads(l)['idx']))
    todo = [r for r in reps if r not in done]
    # hardest-looking first: claimed small min cover / small survivors
    todo.sort(key=lambda r: (claims[r]['min_cons'], claims[r]['surv6_cons']))
    print('todo', len(todo), flush=True)
    t = time.time()
    with open(a.out, 'a') as f, Pool(a.procs) as P:
        for i, rec in enumerate(P.imap_unordered(evaluate, [(r, claims[r], a.budget) for r in todo])):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(i, '%.0fs' % (time.time() - t), rec['idx'], 'lb', rec['lb_cover'], rec['lb_method'],
                  'surv_lb', rec['surv_lb'], rec['surv_method'], 'claim', rec['claim']['min_cons'],
                  rec['claim']['surv6_cons'], 'nmax', rec['nmax_all'], rec['claim']['nmax'],
                  '%.1fs' % rec['time'], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
