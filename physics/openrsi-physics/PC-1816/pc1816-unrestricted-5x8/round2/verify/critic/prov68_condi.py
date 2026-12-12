#!/usr/bin/env python3
"""Critic spot check (numerical): is M1's provisional block 68 (12 edges, 5 settings) realizable
when G also satisfies state condition (i) s1 < s2 + s3 (and K's T5 bound s3/s1 > 2/19 for k = 5)?
The M1 C3 skeptic found realizations only in a box g_max/g_min <= 676 that ignores condition (i).
Model (as in verify/M1/C3-independent/num_recheck.py): orthonormal bases phi_{x,i} of C^3 and
G = diag(g) > 0 with phi_u^* G phi_v = 0 for every edge (u, v); g_i = s_i^2 (Schmidt squares).
Mode 'box': log-eigenvalues in [-c, c], c = ln(676)/2 (positive control, condition (ii) only).
Mode 'adm': s3 = 1, s2 = 1 + u, s1 = s2 + v with 0 <= v <= 1 - 1e-6 (condition (i)) and s1 <= 9.5 (T5, k=5).
"""
import json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy.optimize import least_squares

EDGES = [[[0, 2], [1, 1]], [[0, 2], [2, 1]], [[0, 2], [3, 1]], [[1, 0], [4, 0]], [[1, 2], [2, 0]],
         [[1, 2], [4, 2]], [[2, 0], [3, 1]], [[2, 1], [3, 0]], [[2, 1], [3, 1]], [[2, 2], [4, 0]],
         [[3, 0], [4, 1]], [[3, 0], [4, 2]]]
P = 5
n = 3 * P

def gvec(p, mode):
    if mode == 'box':
        return np.exp(p)
    u, v = p
    s3 = 1.0; s2 = 1.0 + u; s1 = s2 + v
    return np.array([s1 * s1, s2 * s2, s3 * s3])

def resid(z, mode, npar):
    V = (z[:3 * n] + 1j * z[3 * n:6 * n]).reshape(n, 3)
    g = gvec(z[6 * n:6 * n + npar], mode)
    r = []
    for x in range(P):
        M = V[3 * x:3 * x + 3]
        O = M.conj() @ M.T - np.eye(3)
        iu = np.triu_indices(3)
        r.append(O[iu].real); r.append(O[iu].imag)
    for (x, i), (y, j) in EDGES:
        a = V[3 * x + i]; b = V[3 * y + j]
        f = np.sum(a.conj() * g * b)
        sc = np.sqrt(np.sum(np.abs(a) ** 2 * g) * np.sum(np.abs(b) ** 2 * g))
        r.append(np.array([(f / sc).real, (f / sc).imag]))
    return np.concatenate(r)

def run(mode, starts, seed0):
    npar = 3 if mode == 'box' else 2
    c = np.log(676.0) / 2
    lb = np.full(6 * n + npar, -np.inf); ub = np.full(6 * n + npar, np.inf)
    if mode == 'box':
        lb[-3:] = -c; ub[-3:] = c
    else:
        lb[-2:] = [0.0, 0.0]; ub[-2:] = [7.5, 1.0 - 1e-6]
    best = None; nreal = 0; recs = []
    for k in range(starts):
        rng = np.random.default_rng(seed0 + k)
        Vs = []
        for x in range(P):
            Q, R = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            Vs.extend(Q.T)
        V = np.array(Vs)
        if mode == 'box':
            p0 = rng.uniform(-c, c, size=3)
        else:
            p0 = np.array([rng.uniform(0, 7.5), rng.uniform(0, 1 - 1e-6)])
        z0 = np.concatenate([V.real.ravel(), V.imag.ravel(), np.clip(p0, lb[-npar:] + 1e-9, ub[-npar:] - 1e-9)])
        sol = least_squares(resid, z0, args=(mode, npar), bounds=(lb, ub), method='trf', max_nfev=800,
                            xtol=1e-15, ftol=1e-15, gtol=1e-15)
        mr = float(np.max(np.abs(sol.fun)))
        g = gvec(sol.x[-npar:], mode)
        gs = np.sort(g)[::-1]; s = np.sqrt(gs)
        rec = {'start': k, 'maxres': mr, 'g_sorted': gs.tolist(), 'ratio': float(gs[0] / gs[2]),
               'cond_i_margin_s2+s3-s1': float(s[1] + s[2] - s[0])}
        recs.append(rec)
        if mr < 1e-9:
            nreal += 1
        if best is None or mr < best['maxres']:
            best = rec
    return {'mode': mode, 'starts': starts, 'n_realizable(maxres<1e-9)': nreal, 'best': best,
            'maxres_quantiles': np.quantile([r['maxres'] for r in recs], [0, 0.1, 0.5]).tolist(),
            'realizable_examples': [r for r in recs if r['maxres'] < 1e-9][:5]}

if __name__ == '__main__':
    t0 = time.time()
    out = {'note': __doc__, 'edges': EDGES}
    nb = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    na = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    W = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M1/C3-independent/prov68_realization_r400.json'))
    Vw = np.array(W['alice_vectors_re']) + 1j * np.array(W['alice_vectors_im'])
    zw = np.concatenate([Vw.real.ravel(), Vw.imag.ravel(), np.log(np.array(W['G_diag']))])
    gw = np.sort(np.array(W['G_diag']))[::-1]; sw = np.sqrt(gw)
    out['witness_control'] = {'maxres_at_skeptic_witness': float(np.max(np.abs(resid(zw, 'box', 3)))),
                              'witness_g_sorted': gw.tolist(), 'witness_cond_i_margin_s2+s3-s1': float(sw[1] + sw[2] - sw[0])}
    print('witness control', out['witness_control'], flush=True)
    out['box'] = run('box', nb, 1000)
    print('box done', time.time() - t0, out['box']['n_realizable(maxres<1e-9)'], out['box']['best'], flush=True)
    out['adm'] = run('adm', na, 5000)
    print('adm done', time.time() - t0, out['adm']['n_realizable(maxres<1e-9)'], out['adm']['best'], flush=True)
    out['seconds'] = time.time() - t0
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prov68_condi.json'), 'w'), indent=1)
