#!/usr/bin/env python3
"""Verifier C4: SCS cross-check (argmax direction of the track) for the 10 'larger' orbits whose W
is lower-dimensional (both +-D_k supports ~0 for several k), where the interior certificate does
not apply.  Numerical."""
import itertools, json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
import scs
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlib, full_bound as FB
T = {tuple(json.loads(l)['idx']): json.loads(l) for l in open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/wset7.jsonl')}
cases = json.loads(sys.argv[1])
D16 = {(k, s): d for (k, s, d) in wlib.gellmann16()}
with open('scs_lowdim.jsonl', 'a') as f:
    for idx in cases:
        best = max(T[tuple(idx)]['directions'], key=lambda x: x['ext'])
        ks = (best['k'], best['sign'])
        cfg = wlib.Config(idx)
        blocks = sorted(set(cfg.word_rays(w) for w in itertools.product(range(3), repeat=7)))
        A, b, cones, n, neq = FB.build(cfg, blocks)
        nr = sum(len(bk) for bk in blocks)
        c = np.zeros(n); c[:9] = -D16[ks]
        t0 = time.time()
        sol = scs.SCS({'A': A.tocsc(), 'b': b, 'c': c}, {'z': neq, 'q': [4] * nr}, eps_abs=1e-9, eps_rel=1e-9,
                      max_iters=20000, verbose=False).solve()
        x = np.array(sol['x']); g = x[:9]
        rec = {'idx': idx, 'k': ks[0], 'sign': ks[1], 'track_ext': best['ext'], 'scs_ext': float(D16[ks] @ g),
               'scs_status': sol['info']['status'], 'iters': int(sol['info']['iter']),
               'eq_resid': float(np.abs(A[:neq] @ x - b[:neq]).max()), 'time': time.time() - t0}
        f.write(json.dumps(rec) + '\n'); f.flush()
        print(rec, flush=True)
