#!/usr/bin/env python3
"""Column generation at G = I with BOTTOM-UP threshold pricing (claim N6, hard orbit).
Same model/relaxation as cover_check_t.py (outer-relaxed feasibility => valid bounds).
Pricing: DFS over supp(mu) words (decreasing weight) through feasible prefixes
(feasibility is down-closed), pruning branches whose weight + remaining weight
<= max(best, tau), tau = sum(mu)/(TARGET+0.002).  If the DFS completes without a set
heavier than tau, U <= tau and the Farley bound sum(mu)/U > TARGET (valid).
Usage: cover_bu.py out.json seconds idx target   (env WARM = # greedy warm-start columns)"""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cover_check_t as CC

def bu_price(C, mu, tau, deadline, want=30):
    S = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-12]
    wts = [float(mu[i]) for i in S]
    suffix = np.concatenate([np.cumsum(wts[::-1])[::-1], [0.0]])
    comp = [C.masks[:, w] for w in S]
    st = {'best': 0.0, 'found': [], 'complete': True, 'nodes': 0}
    def dfs(cm, start, weight):
        st['nodes'] += 1
        if weight > tau and weight > 1 + 1e-9:
            st['found'].append((weight, cm.copy()))
            if weight > st['best']:
                st['best'] = weight
        elif weight > st['best']:
            st['best'] = weight
        if time.time() > deadline or len(st['found']) >= want:
            st['complete'] = False if time.time() > deadline else st['complete']
            return
        for i in range(start, len(S)):
            if weight + suffix[i] <= max(tau, 1 + 1e-9) + 1e-12 and weight + suffix[i] <= st['best'] + 1e-12:
                return
            if weight + suffix[i] <= max(tau, 1 + 1e-9) + 1e-12:
                return
            c2 = cm & comp[i] if cm is not None else comp[i]
            if not c2.any():
                continue
            if not C.feasible([int(g) for g in np.where(c2)[0]]):
                continue
            dfs(c2, i + 1, weight + wts[i])
            if time.time() > deadline or len(st['found']) >= want:
                return
    dfs(None, 0, 0.0)
    timed_out = time.time() > deadline
    return st, timed_out

def main():
    outp, secs, idx, target = sys.argv[1], float(sys.argv[2]), [int(t) for t in sys.argv[3].split(',')], float(sys.argv[4])
    WARM = int(os.environ.get('WARM', '2187'))
    t0 = time.time()
    C = CC.Config(idx)
    nw = len(C.words)
    cols = [np.eye(nw, dtype=bool)[i] for i in range(nw)]
    rng = np.random.default_rng(1)
    for start in rng.permutation(nw)[:WARM]:
        cm = C.masks[:, start].copy(); fails = 0
        for w in rng.permutation(nw):
            if fails >= 25: break
            c2 = cm & C.masks[:, w]
            if (c2 == cm).all(): continue
            if c2.any() and C.feasible([int(g) for g in np.where(c2)[0]]):
                cm = c2; fails = 0
            else:
                fails += 1
        cols.append(C.masks[cm].all(axis=0))
    print('warm done %.1fs cols %d' % (time.time() - t0, len(cols)), flush=True)
    hist = []; best_lb = 0.0; res = {}
    it = 0
    while time.time() - t0 < secs:
        val, mu = CC.master(cols, nw)
        tau = float(mu.sum()) / (target + 0.002)
        st, timed_out = bu_price(C, mu, tau, min(t0 + secs, time.time() + 240))
        if not st['found'] and not timed_out:
            U = max(tau, 1.0)   # no relaxed-feasible set heavier than tau (complete search)
            lb = float(mu.sum() / U)
        else:
            U = None; lb = 0.0
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'lp': float(val), 'tau': tau, 'nfound': len(st['found']), 'timed_out': timed_out,
               'nodes': st['nodes'], 'farley': lb, 'best_lb': best_lb, 't': round(time.time() - t0, 1)}
        hist.append(rec); print(json.dumps(rec), flush=True)
        res = {'idx': idx, 'best_farley_lb': best_lb, 'hist': hist, 'target_reached': best_lb > target,
               'label': 'numerical (bottom-up threshold pricing over outer-relaxed family)'}
        if best_lb > target:
            res['mu_at_target'] = [float(x) for x in mu]
            json.dump(res, open(outp, 'w'), indent=1)
            break
        json.dump(res, open(outp, 'w'), indent=1)
        if timed_out and not st['found']:
            break
        for wgt, cm in st['found']:
            cols.append(C.masks[cm].all(axis=0))
        it += 1
    print('FINAL', json.dumps({k: v for k, v in res.items() if k not in ('hist', 'mu_at_target')}), flush=True)

if __name__ == '__main__':
    main()
