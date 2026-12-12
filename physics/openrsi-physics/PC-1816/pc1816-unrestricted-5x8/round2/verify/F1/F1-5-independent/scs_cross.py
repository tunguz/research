#!/usr/bin/env python3
"""Second-solver cross-check (SCS through cvxpy) with yet another formulation:
complex Hermitian PSD variables Z with the linear kernel constraint Z a = 0 for each
plane (no orthonormal-complement parametrisation), distance objective
min ||G1 - G2||_F with G1 in cone(elig T), G2 in W_A, both trace one.
Also checks that I/3 lies in every word cone K(w) (all 2187 words) with Clarabel
(so I/3 is in W).  Usage: scs_cross.py  -> scs_cross.json"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wa_dist as WD  # this folder's own module


def scs_dist(Mo, E, words):
    import cvxpy as cp
    gl = np.nonzero(E)[0]
    Ls = [g for g in gl if g < Mo.nl]
    Ps = [g - Mo.nl for g in gl if g >= Mo.nl]
    cons = []
    G1 = 0
    if Ls:
        c = cp.Variable(len(Ls), nonneg=True)
        G1 = G1 + sum(c[q] * np.outer(Mo.lines[g], Mo.lines[g].conj()) for q, g in enumerate(Ls))
    for p in Ps:
        Y = cp.Variable((3, 3), hermitian=True)
        a = Mo.distinct[p]
        cons += [Y >> 0, Y @ a == 0]
        G1 = G1 + Y
    G2 = cp.Variable((3, 3), hermitian=True)
    cons += [cp.real(cp.trace(G1)) == 1, cp.real(cp.trace(G2)) == 1]
    for w in words:
        acc = 0
        for p in Mo.word_planes(w):
            Z = cp.Variable((3, 3), hermitian=True)
            cons += [Z >> 0, Z @ Mo.distinct[p] == 0]
            acc = acc + Z
        cons.append(acc == G2)
    prob = cp.Problem(cp.Minimize(cp.norm(G1 - G2, 'fro')), cons)
    prob.solve(solver=cp.SCS, eps=1e-7, max_iters=20000)
    return float(prob.value), prob.status


def main():
    Mo = WD.Model()
    R = np.load(os.path.join(HERE, 'closed_reps_600.npz'))
    Es, sizes = R['E'], R['sizes']
    import glob
    recs = []
    for f in sorted(glob.glob(os.path.join(HERE, 'wa_dist_p*.jsonl'))):
        recs += [json.loads(l) for l in open(f)]
    byk = {r['k']: r for r in recs}
    meets = [r['k'] for r in recs if r['dist'] < 1e-6]
    track_unresolved = [1948, 2776, 4057, 4654, 5685]     # my indices of the track's 5 InsufficientProgress sets
    nomeet = sorted([r for r in recs if r['dist'] > 1e-6], key=lambda r: r['dist'])
    smallest = [r['k'] for r in nomeet[:15]]
    rng = np.random.default_rng(20261207)
    rand = [int(k) for k in rng.choice([r['k'] for r in nomeet[15:]], size=15, replace=False)]
    almost = [r['k'] for r in recs if r['status'] != 'Solved'][:10]
    todo = []
    for k in meets + track_unresolved + smallest + almost + rand:
        if k not in todo:
            todo.append(k)
    out = {'items': []}
    t0 = time.time()
    for k in todo:
        d, st = scs_dist(Mo, Es[k], Mo.A)
        out['items'].append({'k': int(k), 'size': int(sizes[k]), 'clarabel_dist': byk[k]['dist'],
                             'clarabel_status': byk[k]['status'], 'scs_dist': d, 'scs_status': st})
        print(k, sizes[k], '%.3e' % byk[k]['dist'], byk[k]['status'], '| SCS %.3e' % d, st, '%.0fs' % (time.time() - t0), flush=True)
        json.dump(out, open(os.path.join(HERE, 'scs_cross.json'), 'w'), indent=1)
    agree = all(((it['clarabel_dist'] < 1e-6) == (it['scs_dist'] < 1e-4)) for it in out['items'])
    out['classification_agrees(clarabel<1e-6 vs scs<1e-4)'] = agree
    # I/3 in every word cone
    worst = 0.0
    bad = []
    for w in range(3 ** 7):
        E = np.zeros(Mo.ng, dtype=bool)
        for p in Mo.word_planes(w):
            E[Mo.nl + p] = True
        d, st, _, _ = Mo.dist(E, G2fixed=np.eye(3) / 3)
        worst = max(worst, d)
        if d > 1e-6:
            bad.append((w, d, st))
    out['I3_in_all_word_cones'] = {'max_dist': worst, 'n_bad(>1e-6)': len(bad), 'bad': bad[:20]}
    print('I/3 word cones: max dist', worst, 'bad', len(bad))
    json.dump(out, open(os.path.join(HERE, 'scs_cross.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
