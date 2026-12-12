"""Diagnose large witness distances: recompute the worst words with alternative solver settings
(Clarabel tighter / more iterations, and CVXPY+SCS high accuracy) - numerical."""
import json, sys, itertools, numpy as np
sys.path.insert(0, '.')
import wlib, clarabel
from scipy import sparse
L = {tuple(json.loads(l)['idx']): json.loads(l) for l in open('w143_tol1e-8.jsonl')}
T = {tuple(json.loads(l)['idx']): json.loads(l) for l in open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/wset7.jsonl')}
worst_track = max(L.values(), key=lambda d: d.get('track_witness_check', {}).get('maxdist_allwords', 0))
cases = [((1, 2, 3, 10, 12, 16, 18), 'mine'), (tuple(worst_track['idx']), 'track')]
out = []
for idx, which in cases:
    d = L[idx]
    cfg = wlib.Config(list(idx))
    if which == 'mine':
        k, s = d['my_witness']['k'], d['my_witness']['sign']
        g = np.array([r['g'] for r in d['directions'] if r['k'] == k and r['sign'] == s][0])
    else:
        Gt = np.array([[complex(a, b) for a, b in row] for row in T[idx]['witness']['G']])
        g = wlib.h2x(Gt)
    cache = {}
    res = []
    for w in itertools.product(range(3), repeat=7):
        key = cfg.word_rays(w)
        if key not in cache:
            cache[key] = cfg.dist(list(key), g)
        res.append((cache[key][0], cache[key][1], key, w))
    res.sort(reverse=True)
    print(idx, which, 'top:', [(f'{r[0]:.2e}', r[1]) for r in res[:5]])
    # re-solve the top keys with alternative settings
    st2 = clarabel.DefaultSettings(); st2.verbose = False; st2.max_iter = 1000
    st2.tol_gap_abs = 1e-12; st2.tol_gap_rel = 1e-12; st2.tol_feas = 1e-12; st2.tol_ktratio = 1e-10
    st2.equilibrate_enable = False
    import cvxpy as cp
    seen = set()
    for r in res[:6]:
        key = r[2]
        if key in seen: continue
        seen.add(key)
        cfg.st, old = st2, cfg.st
        d2 = cfg.dist(list(key), g)
        cfg.st = old
        # SCS via cvxpy: minimize ||g - sum M u|| with 2x2 Hermitian PSD blocks
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in key]
        Gm = wlib.x2h(g)
        expr = 0
        for X, ray in zip(Xs, key):
            B = wlib.perp_basis(cfg.rays[ray])
            expr = expr + B @ X @ B.conj().T
        prob = cp.Problem(cp.Minimize(cp.norm(Gm - expr, 'fro')), [X >> 0 for X in Xs])
        prob.solve(solver='SCS', eps_abs=1e-12, eps_rel=1e-12, max_iters=200000)
        # numpy re-check of SCS decomposition after projecting blocks to PSD
        S = np.zeros((3, 3), complex)
        for X, ray in zip(Xs, key):
            Xv = X.value; Xv = (Xv + Xv.conj().T) / 2
            ev, V = np.linalg.eigh(Xv); Xp = (V * np.maximum(ev, 0)) @ V.conj().T
            B = wlib.perp_basis(cfg.rays[ray]); S += B @ Xp @ B.conj().T
        d_scs = float(np.linalg.norm(Gm - S))
        print('  key', key, 'default %.2e' % r[0], r[1], '| tight %.2e' % d2[0], d2[1], '| SCS %.2e' % d_scs, prob.status)
        out.append({'idx': list(idx), 'which': which, 'rays': list(key), 'dist_default': r[0], 'status_default': r[1],
                    'dist_tight_noequil': d2[0], 'status_tight': d2[1], 'dist_scs_rechecked': d_scs, 'scs_status': prob.status})
json.dump(out, open('diag_witness.json', 'w'), indent=1)
