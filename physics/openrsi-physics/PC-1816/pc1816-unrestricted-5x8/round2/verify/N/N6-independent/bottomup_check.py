#!/usr/bin/env python3
"""Bottom-up exact pricing of a given dual vector mu at G = I (claim N6):
max mu(T) over word sets T whose compatible generators pass our (outer-relaxed)
feasibility test (cover_check_t.Config.feasible).  Feasibility is down-closed, so
every feasible T is reached by adding words one at a time through feasible prefixes;
DFS over words of supp(mu) in decreasing-weight order with the bound
weight + (remaining weight) <= best.  Exact (complete) unless the time cap is hit.
Used on the track's saved final duals for [10,11,13,14,16,18,19] (symcg_I_*.json).
Usage: bottomup_check.py symcg.json out.json seconds"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cover_check_t as CC  # noqa: E402


def main():
    src, outp, secs = sys.argv[1], sys.argv[2], float(sys.argv[3])
    d = json.load(open(src))
    idx = d['idx']
    C = CC.Config(idx)
    assert [tuple(w) for w in d['words']] == [tuple(w) for w in C.words]
    mu = np.maximum(np.array(d['final_mu'], dtype=float), 0.0)
    mu[mu < 1e-6] = 0.0
    S = [int(i) for i in np.argsort(-mu) if mu[i] > 0]
    wts = [float(mu[i]) for i in S]
    suffix = np.concatenate([np.cumsum(wts[::-1])[::-1], [0.0]])
    comp = [C.masks[:, w] for w in S]
    t0 = time.time()
    st = {'best': 0.0, 'bestT': None, 'nodes': 0, 'lp': 0, 'complete': True}

    def dfs(T, cm, start, weight):
        st['nodes'] += 1
        if weight > st['best']:
            st['best'] = weight
            st['bestT'] = list(T)
        if time.time() - t0 > secs:
            st['complete'] = False
            return
        for i in range(start, len(S)):
            if weight + suffix[i] <= st['best'] + 1e-12:
                return
            c2 = cm & comp[i] if cm is not None else comp[i]
            if not c2.any():
                continue
            gens = [int(g) for g in np.where(c2)[0]]
            st['lp'] += 1
            if not C.feasible(gens):
                continue
            dfs(T + [S[i]], c2, i + 1, weight + wts[i])
            if not st['complete']:
                return

    dfs([], None, 0, 0.0)
    U = st['best']
    out = {'idx': idx, 'sum_mu': float(mu.sum()), 'n_support': len(S), 'max_mu_T_relaxed': U,
           'complete': st['complete'], 'nodes': st['nodes'], 'feasibility_tests': st['lp'],
           'best_set_words': [list(C.words[w]) for w in (st['bestT'] or [])],
           'farley_lb': float(mu.sum() / max(1.0, U)) if st['complete'] else None,
           'time': round(time.time() - t0, 1),
           'label': 'numerical (track duals re-priced by our own exact bottom-up search over the relaxed family)'}
    json.dump(out, open(outp, 'w'), indent=1)
    print(json.dumps(out), flush=True)


if __name__ == '__main__':
    main()
