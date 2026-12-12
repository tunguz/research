#!/usr/bin/env python3
"""Numerical spot check (independent code) of W membership of a few of the
track's exact points for eis21_24:Z6c_13_o6.  For every word w (3^7) solve
  max s  s.t.  sum_{a in w} B_a Y_a B_a^dag = G,  Y_a >= s I_2
(B_a an orthonormal basis of a^perp, steered rays = stored vectors).  s* >= 0
<=> w excludable at G (numerically); min_w s* > 0 means G is robustly inside W.
Normalisation: tr G = 1 (as stored).  Output JSON with min s* per point.
"""
import itertools
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
PC = os.path.join(ROOT, 'round2', 'phasecopy')
CFG = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'cfg_eis.json')
OUT = os.path.dirname(os.path.abspath(__file__))


def perp_onb(a):
    a = a / np.linalg.norm(a)
    # columns spanning {v : a^dag v = 0}
    P = np.eye(3) - np.outer(a, a.conj())
    u, s, vh = np.linalg.svd(P)
    return u[:, :2]


def work(args):
    import cvxpy as cp
    label, Gf, words, rays = args
    t0 = time.time()
    res = []
    for w in words:
        R = [rays[x][o] for x, o in enumerate(w)]
        # merge parallel rays
        uniq = []
        for a in R:
            if not any(abs(abs(np.vdot(a, b)) - np.linalg.norm(a) * np.linalg.norm(b)) < 1e-9 for b in uniq):
                uniq.append(a)
        s = cp.Variable()
        Ys = [cp.Variable((2, 2), hermitian=True) for _ in uniq]
        S = 0
        cons = []
        for a, Y in zip(uniq, Ys):
            B = perp_onb(a)
            S = S + B @ Y @ B.conj().T
            cons.append(Y - s * np.eye(2) >> 0)
        cons.append(S == Gf)
        prob = cp.Problem(cp.Maximize(s), cons)
        try:
            prob.solve(solver='CLARABEL')
            val = prob.value if prob.status in ('optimal', 'optimal_inaccurate') else (-np.inf if prob.status.startswith('infeasible') else None)
            st = prob.status
        except Exception as e:  # noqa: BLE001
            val, st = None, 'error %r' % e
        res.append((list(w), val, st))
    return label, res, time.time() - t0


def main():
    cfg = [c for c in json.load(open(CFG)) if c['name'] == 'eis21_24:Z6c_13_o6'][0]
    rays = [[np.array([complex(*z) for z in v]) for v in B] for B in cfg['alice']]
    pts = json.load(open(os.path.join(PC, 'certs', 'pointsG_target.json')))['points']
    want = sys.argv[1:] or ['I/3', 'dir7+', 'dir1+', 'dir3+']
    from fractions import Fraction as Fr
    om = complex(-0.5, 3 ** 0.5 / 2)
    sel = []
    for P in pts:
        if P['label'] in want:
            G = np.array([[float(Fr(z[0])) + float(Fr(z[1])) * om for z in row] for row in P['G']])
            sel.append((P['label'], G))
    allw = list(itertools.product(range(3), repeat=7))
    tasks = []
    for lab, G in sel:
        half = len(allw) // 2
        tasks.append((lab, G, allw[:half], rays))
        tasks.append((lab, G, allw[half:], rays))
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    summary = {}
    with ctx.Pool(2) as pool:
        for lab, res, dt in pool.imap_unordered(work, tasks):
            d = summary.setdefault(lab, {'vals': [], 'bad': [], 'time': 0.0})
            d['time'] += dt
            for w, val, st in res:
                if val is None or val == -np.inf or val < 0:
                    d['bad'].append((w, val, st))
                else:
                    d['vals'].append(val)
            print(lab, 'chunk done', len(res), 'words', '%.0fs' % dt, flush=True)
    out = {}
    for lab, d in summary.items():
        out[lab] = {'n_words_solved_feasible': len(d['vals']), 'min_s': min(d['vals']) if d['vals'] else None,
                    'n_bad': len(d['bad']), 'bad': d['bad'][:20], 'time': d['time'],
                    'eig': sorted(np.linalg.eigvalsh(dict(sel)[lab]).tolist())}
    json.dump(out, open(os.path.join(OUT, 'wmember_spot.json'), 'w'), indent=1, default=str)
    print(json.dumps({k: {kk: v[kk] for kk in ('n_words_solved_feasible', 'min_s', 'n_bad', 'eig', 'time')} for k, v in out.items()}, indent=1))


if __name__ == '__main__':
    main()
