#!/usr/bin/env python3
"""Re-price the track's saved final dual weights mu (symcg_I_*.json, field final_mu)
with OUR OWN pricing (cover_check.price: best-first over closed sets, exact over an
outer relaxation of the excludable family).  For a target t, the search proves
max mu(T) < sum(mu)/t (Farley bound > t) or finds a heavier excludable-relaxed set.
The bound's validity depends only on mu >= 0 and our pricing, not on the track's code.
Usage: mu_check.py symcg.json out.json seconds t1 [t2 ...]"""
import itertools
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
    targets = [float(t) for t in sys.argv[4:]]
    d = json.load(open(src))
    idx = d['idx']
    C = CC.Config(idx)
    words_track = [tuple(w) for w in d['words']]
    assert words_track == [tuple(w) for w in C.words], 'word order differs'
    mu = np.maximum(np.array(d["final_mu"], dtype=float), 0.0)
    mu[mu < 1e-6] = 0.0   # truncation keeps mu >= 0, so the Farley bound stays valid
    out = {'idx': idx, 'sum_mu': float(mu.sum()), 'n_support': int((mu > 1e-12).sum()), 'runs': []}
    for t in targets:
        t0 = time.time()
        tau = float(mu.sum()) / t
        U, found, nodes, exact = CC.price(C, mu, time.time() + secs, max_nodes=10 ** 7, want=1, tau=tau)
        rec = {'target': t, 'tau': tau, 'U': float(U), 'found_heavier': bool(found), 'nodes': nodes,
               'search_complete': bool(exact), 'farley_lb': float(mu.sum() / max(1.0, U)) if exact else None,
               'time': round(time.time() - t0, 1)}
        out['runs'].append(rec)
        print(json.dumps(rec), flush=True)
        json.dump(out, open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
