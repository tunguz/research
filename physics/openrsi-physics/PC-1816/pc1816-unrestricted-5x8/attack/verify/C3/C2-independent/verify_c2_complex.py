#!/usr/bin/env python3
"""Independent numerical re-check of the complex-seed part of claim C2
(14/25 Eisenstein, 31/72 Gaussian polygons empty).

Two methods, both different from the track's single HiGHS feasibility LP:
  (1) Fourier-Motzkin elimination in 60-digit mpmath arithmetic, with
      |o_l| = sqrt(N_l) where N_l = k |m_l|^2 is checked to be an integer;
  (2) a margin LP (HiGHS): t* = max t s.t. A_r x + t |A_r| <= 0, x in simplex.
      t* > 0: nonempty with interior; t* < 0: empty with margin; t* ~ 0: degenerate.
Ties (|decisive quantity| < 1e-40 in (1) or |t*| < 1e-9 in (2)) are flagged.
"""
import json
import os

import mpmath as mp
import numpy as np
from scipy.optimize import linprog

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
OUT = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 60
EPS = mp.mpf('1e-40')


def rows_from_abs(absO):
    rows = []
    for j in range(3):
        o = [absO[l][j] for l in range(3)]
        for k in range(3):
            a = [-o[l] for l in range(3)]
            a[k] = o[k]
            rows.append(a)
    for l in range(3):
        a = [mp.mpf(0)] * 3
        a[l] = mp.mpf(-1)
        rows.append(a)
    return rows


def fm(rows):
    cons = [(a[0] - a[2], a[1] - a[2], -a[2]) for a in rows]
    ties = []

    def sgn(v):
        if abs(v) < EPS:
            if v != 0:
                ties.append(float(v))
            return 0
        return 1 if v > 0 else -1

    def elim(cs, idx):
        P = [c for c in cs if sgn(c[idx]) > 0]
        N = [c for c in cs if sgn(c[idx]) < 0]
        Z = [c for c in cs if sgn(c[idx]) == 0]
        out = [tuple(0 if (t == idx) else c[t] for t in range(2)) + (c[2],) if False else c for c in Z]
        for p in P:
            for q in N:
                lam, mu = -q[idx], p[idx]
                out.append((lam * p[0] + mu * q[0], lam * p[1] + mu * q[1], lam * p[2] + mu * q[2]))
        return out

    c1 = elim(cons, 1)
    c0 = elim(c1, 0)
    # normalise each final constraint 0 <= d by the size of its x-free derivation is not
    # available; use d relative to max |d| as decisive quantity
    ds = [c[2] for c in c0]
    neg = [d for d in ds if d < 0]
    min_d = min(ds) if ds else mp.mpf(1)
    status = 'empty' if any(d < -EPS for d in ds) else 'nonempty'
    near = [float(d) for d in ds if abs(d) < EPS]
    return status, float(min_d), ties, near


def margin_lp(absf):
    rows = []
    for j in range(3):
        o = [absf[l][j] for l in range(3)]
        for k in range(3):
            a = [-o[l] for l in range(3)]
            a[k] = o[k]
            rows.append(a)
    for l in range(3):
        a = [0.0] * 3
        a[l] = -1.0
        rows.append(a)
    A = np.array(rows)
    nr = np.linalg.norm(A, axis=1)
    # variables x1,x2,x3,t ; maximise t
    A_ub = np.hstack([A, nr[:, None]])
    res = linprog(np.array([0, 0, 0, -1.0]), A_ub=A_ub, b_ub=np.zeros(len(rows)),
                  A_eq=np.array([[1, 1, 1, 0.0]]), b_eq=[1], bounds=[(None, None)] * 3 + [(-10, 10)],
                  method='highs')
    assert res.status == 0
    return float(res.x[3])


def main():
    out = {}
    for fam, sf, tf in [('eis', 'seeds_eis21.json', 'tri_cover_eis21.json'),
                        ('gauss', 'seeds_gauss26.json', 'tri_cover_gauss26.json')]:
        seeds = json.load(open(os.path.join(FAM, 'data', sf)))
        track = json.load(open(os.path.join(FAM, 'data', tf)))
        recs = []
        for idx, s in enumerate(seeds):
            k = s['k']
            M = np.array([[complex(*z) for z in row] for row in s['matrix']])
            uni_err = float(np.abs(M.conj().T @ M - np.eye(3)).max())
            N = k * np.abs(M) ** 2
            Ni = np.rint(N).astype(int)
            int_err = float(np.abs(N - Ni).max())
            absO = [[mp.sqrt(int(Ni[l][j])) for j in range(3)] for l in range(3)]
            status, min_d, ties, near = fm(rows_from_abs(absO))
            t = margin_lp(np.sqrt(Ni.astype(float)).tolist())
            recs.append({'index': idx, 'k': k, 'N': Ni.tolist(), 'unitarity_err': uni_err, 'int_err': int_err,
                         'fm_status': status, 'fm_min_d': min_d, 'fm_ties': ties, 'fm_near_zero_d': near,
                         'lp_margin_t': t, 'lp_status': 'empty' if t < -1e-9 else ('nonempty' if t > 1e-9 else 'degenerate'),
                         'track_region_empty': track[idx]['region_empty']})
        n_fm = sum(r['fm_status'] == 'empty' for r in recs)
        n_lp = sum(r['lp_status'] == 'empty' for r in recs)
        n_tr = sum(r['track_region_empty'] for r in recs)
        mism = [r['index'] for r in recs if (r['fm_status'] == 'empty') != r['track_region_empty']]
        degenerate = [r['index'] for r in recs if r['lp_status'] == 'degenerate' or r['fm_ties'] or r['fm_near_zero_d']]
        out[fam] = {'n_seeds': len(recs), 'empty_fm': n_fm, 'empty_lp_margin': n_lp, 'empty_track': n_tr,
                    'mismatch_fm_vs_track': mism, 'flagged_degenerate': degenerate,
                    'min_abs_lp_margin': min(abs(r['lp_margin_t']) for r in recs),
                    'max_unitarity_err': max(r['unitarity_err'] for r in recs),
                    'max_int_err': max(r['int_err'] for r in recs), 'records': recs}
        print(fam, {kk: v for kk, v in out[fam].items() if kk != 'records'})
    json.dump(out, open(os.path.join(OUT, 'c2_complex_results.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
