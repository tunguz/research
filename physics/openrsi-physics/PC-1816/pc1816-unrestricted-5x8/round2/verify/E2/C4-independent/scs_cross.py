#!/usr/bin/env python3
"""Verifier C4: solver-independent cross-check of full-W support values with SCS (first-order
ADMM solver; Clarabel is used everywhere else, by me and by the track).  Same full-W SOCP
(all words).  Numerical, SCS accuracy ~1e-7..1e-9."""
import itertools, json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
import scs
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlib, full_bound as FB
cases = [([0, 1, 4, 10, 11, 13, 15], (0, 1)), ([1, 2, 4, 10, 11, 18, 19], (0, 1)),
         ([0, 1, 2, 3, 10, 12, 14], (0, 1)), ([0, 1, 2, 3, 10, 12, 14], (2, -1)),
         ([0, 1, 4, 10, 11, 12, 14], (0, 1)), ([1, 2, 10, 11, 13, 17, 20], (5, 1))]
D16 = {(k, s): d for (k, s, d) in wlib.gellmann16()}
with open('scs_cross.jsonl', 'a') as f:
    for idx, ks in cases:
        cfg = wlib.Config(idx)
        blocks = sorted(set(cfg.word_rays(w) for w in itertools.product(range(3), repeat=7)))
        A, b, cones, n, neq = FB.build(cfg, blocks)
        nr = sum(len(bk) for bk in blocks)
        c = np.zeros(n); c[:9] = -D16[ks]
        data = {'A': A.tocsc(), 'b': b, 'c': c}
        cone = {'z': neq, 'q': [4] * nr}
        t0 = time.time()
        solver = scs.SCS(data, cone, eps_abs=1e-9, eps_rel=1e-9, max_iters=200000, verbose=False)
        sol = solver.solve()
        g = np.array(sol['x'][:9])
        x = np.array(sol['x'])
        res_eq = float(np.abs(A[:neq] @ x - b[:neq]).max())
        rec = {'idx': idx, 'k': ks[0], 'sign': ks[1], 'scs_ext': float(D16[ks] @ g), 'scs_status': sol['info']['status'],
               'iters': int(sol['info']['iter']), 'eq_resid': res_eq, 'time': time.time() - t0}
        f.write(json.dumps(rec) + '\n'); f.flush()
        print(rec, flush=True)
