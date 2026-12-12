#!/usr/bin/env python3
"""Stress checks for claim C4 (track F3), built on indep_w.py (independent code).

modes
  member NAME...   I/3 in W (primal, numpy-verified residuals);
                   larger-W orbits: inner point I/3 + 0.9 (G* - I/3) of the farthest
                   computed extreme point must be feasible, I/3 + 1.1 (G* - I/3) must not;
                   {I/3} orbits: I/3 + eps D for random traceless unit D, eps = 1e-3, 1e-4,
                   must all be infeasible.
  dualcert NAME... floating-point-verified dual upper bounds on the 16 Gell-Mann supports:
                   with H_w from the dual solve, delta1 = max violation of the 2x2
                   compressions, delta2 = max violation of tI - C - sum H_w >= 0,
                   h(C) <= t + delta2 + nw * delta1 (shift H_w by delta1 * I).
  eig NAME...      eigenvalue range and purity of W by support-function ascent:
                   v <- top (bottom) eigenvector of argmax_{G in W} v^dag G v (argmin),
                   G <- argmax_{G in W} Tr((G_prev - I/3) G) for purity.
Label: numerical.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_w as IW  # noqa: E402

DATA = os.path.join(HERE, 'data')
I3 = np.eye(3, dtype=complex) / 3


def fn(name, pre):
    return os.path.join(DATA, pre + name.replace(':', '_').replace('|', '-') + '.json')


def load_sup(name):
    return json.load(open(fn(name, 'sup_')))


def toG(p):
    return np.array([[complex(*z) for z in row] for row in p['G']])


def rand_traceless(rng):
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    H = (A + A.conj().T) / 2
    H -= np.trace(H) / 3 * np.eye(3)
    return H / np.linalg.norm(H)


def mode_member(names):
    rng = np.random.default_rng(12345)
    for nm in names:
        t0 = time.time()
        F = IW.Fam(nm)
        sup = load_sup(nm)
        rec = {'name': nm, 'm': F.m}
        rec['I3'] = F.member(I3)
        larger = sup['max_abs_support'] > 1e-6
        rec['larger'] = larger
        if larger:
            best = max(sup['points'].items(), key=lambda kv: np.linalg.norm(toG(kv[1]) - I3))
            Gs = toG(best[1])
            Gs = Gs / np.trace(Gs).real
            rec['dir'] = best[0]
            rec['G_star_eig'] = [float(v) for v in np.linalg.eigvalsh(Gs)]
            rec['dist'] = float(np.linalg.norm(Gs - I3))
            for lam in (0.9, 1.1):
                G = I3 + lam * (Gs - I3)
                r = F.member(G)
                r['eig'] = [float(v) for v in np.linalg.eigvalsh(G)]
                rec['lam_%.1f' % lam] = r
        else:
            pert = []
            for eps in (1e-3, 1e-4):
                for _ in range(4):
                    D = rand_traceless(rng)
                    r = F.member(I3 + eps * D)
                    pert.append({'eps': eps, 'status': r['status'], 'max_residual': r.get('max_residual'),
                                 'min_block_eig': r.get('min_block_eig')})
            rec['perturb'] = pert
        rec['time'] = round(time.time() - t0, 1)
        json.dump(rec, open(fn(nm, 'mem_'), 'w'), indent=1)
        summ = {k: (v['status'] if isinstance(v, dict) and 'status' in v else None) for k, v in rec.items()}
        print(nm, json.dumps(summ), [p['status'] for p in rec.get('perturb', [])],
              'I3 res %.2g mineig %.2g' % (rec['I3'].get('max_residual', np.nan), rec['I3'].get('min_block_eig', np.nan)),
              '%.1fs' % rec['time'], flush=True)


def mode_dualcert(names):
    import cvxpy as cp  # noqa: F401
    for nm in names:
        t0 = time.time()
        F = IW.Fam(nm)
        F.build_dual()
        prob, cpar, t, psd, h, nw = F._dual
        out = {'name': nm, 'm': F.m, 'nw': nw, 'dirs': {}}
        for lab, Lm in IW.gellmann():
            for sg in (1, -1):
                C = sg * Lm
                st, v, G = F.support(C)
                if v is None:
                    out['dirs']['%s%+d' % (lab, sg)] = {'status': st}
                    continue
                hv = np.asarray(h.value).reshape(nw, 9)
                tv = float(t.value)
                d1 = 0.0
                S = np.zeros((3, 3), complex)
                for k, w in enumerate(F.words):
                    H = IW.h2H(hv[k])
                    S += H
                    for x in range(F.m):
                        U = F.U[(x, w[x])]
                        e = np.linalg.eigvalsh(U.conj().T @ H @ U)[0]
                        d1 = max(d1, -e)
                d2 = max(0.0, -np.linalg.eigvalsh(tv * np.eye(3) - C - S)[0])
                bound = tv + d2 + nw * d1
                out['dirs']['%s%+d' % (lab, sg)] = {'status': st, 't': tv, 'delta1': d1, 'delta2': d2,
                                                   'verified_upper_bound': bound}
        b = [abs(d['verified_upper_bound']) for d in out['dirs'].values() if 'verified_upper_bound' in d]
        out['max_verified_upper_bound'] = max(d['verified_upper_bound'] for d in out['dirs'].values()
                                              if 'verified_upper_bound' in d)
        out['time'] = round(time.time() - t0, 1)
        json.dump(out, open(fn(nm, 'dcert_'), 'w'), indent=1)
        print(nm, 'max verified upper bound on Gell-Mann supports %.3g' % out['max_verified_upper_bound'],
              '%.1fs' % out['time'], flush=True)


def mode_eig(names, iters=8):
    for nm in names:
        t0 = time.time()
        F = IW.Fam(nm)
        F.build_dual()
        sup = load_sup(nm)
        pts = [toG(p) for p in sup['points'].values() if p is not None]
        pts = [G / np.trace(G).real for G in pts]
        rec = {'name': nm, 'm': F.m}
        # starts: eigenvectors of the 3 extreme points with the extreme eigenvalue
        res_max, res_min = [], []
        for which, sgn, store in (('max', 1, res_max), ('min', -1, res_min)):
            if which == 'max':
                order = sorted(pts, key=lambda G: -np.linalg.eigvalsh(G)[-1])[:3]
            else:
                order = sorted(pts, key=lambda G: np.linalg.eigvalsh(G)[0])[:3]
            for G0 in order:
                ev, V = np.linalg.eigh(G0)
                v = V[:, -1] if which == 'max' else V[:, 0]
                hist = []
                for _ in range(iters):
                    C = sgn * np.outer(v, v.conj())
                    st, val, G = F.support(C)
                    if G is None:
                        hist.append({'status': st}); break
                    G = G / np.trace(G).real
                    ev, V = np.linalg.eigh(G)
                    lam = ev[-1] if which == 'max' else ev[0]
                    hist.append({'support': sgn * val, 'lam': float(lam), 'eig': [float(e) for e in ev]})
                    v_new = V[:, -1] if which == 'max' else V[:, 0]
                    if len(hist) > 1 and abs(hist[-1]['lam'] - hist[-2]['lam']) < 1e-7:
                        break
                    v = v_new
                store.append(hist)
        lmax = max(h[-1].get('lam', -1) for h in res_max if h and 'lam' in h[-1])
        lmin = min(h[-1].get('lam', 9) for h in res_min if h and 'lam' in h[-1])
        # purity ascent from the farthest extreme point
        G = max(pts, key=lambda G: np.linalg.norm(G - I3))
        pur = [float(np.trace(G @ G).real)]
        Gbest = G
        for _ in range(iters):
            st, val, Gn = F.support(G - I3)
            if Gn is None:
                break
            Gn = Gn / np.trace(Gn).real
            pur.append(float(np.trace(Gn @ Gn).real))
            if pur[-1] > max(pur[:-1]):
                Gbest = Gn
            if abs(pur[-1] - pur[-2]) < 1e-8:
                break
            G = Gn
        rec.update({'lam_max_found': float(lmax), 'lam_min_found': float(lmin),
                    'purity_max_found': float(max(pur)), 'purity_hist': pur,
                    'purity_argmax_eig': [float(e) for e in np.linalg.eigvalsh(Gbest)],
                    'hist_max': res_max, 'hist_min': res_min,
                    'extreme_points_eig_range': [float(min(np.linalg.eigvalsh(G)[0] for G in pts)),
                                                 float(max(np.linalg.eigvalsh(G)[-1] for G in pts))],
                    'extreme_points_purity_max': float(max(np.trace(G @ G).real for G in pts))})
        rec['time'] = round(time.time() - t0, 1)
        json.dump(rec, open(fn(nm, 'eig_'), 'w'), indent=1)
        print(nm, 'lam range found [%.4f, %.4f]  (extreme pts [%.4f, %.4f])  purity %.4f (ext pts %.4f)  %.1fs'
              % (lmin, lmax, *rec['extreme_points_eig_range'], rec['purity_max_found'],
                 rec['extreme_points_purity_max'], rec['time']), flush=True)


if __name__ == '__main__':
    mode = sys.argv[1]
    names = sys.argv[2:]
    if len(names) == 1 and os.path.exists(names[0]):
        names = [l.strip() for l in open(names[0]) if l.strip()]
    {'member': mode_member, 'dualcert': mode_dualcert, 'eig': mode_eig}[mode](names)
