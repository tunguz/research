#!/usr/bin/env python3
"""Verifier C4: independent support-function computation of W in the 16 directions
+-D_k for each orbit, by my own cutting-plane loop (master = relaxation over word set S,
separation = Frobenius distance oracle with prefix pruning).  Also:
  * full (no pruning) distance scan of all 2187 words at I/3 (alive check),
  * full scan at my farthest converged point (witness) and the Schmidt conditions,
  * full scan at the TRACK's reported witness point (re-verification of their evidence).
Usage: run_w.py JOBS.json OUT.jsonl TOL SEED [procs]
Numerical."""
import json
import os
import random
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
TRACK_W = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/wset7.jsonl'


def mat_from_track(Gl):
    return np.array([[complex(a, b) for a, b in row] for row in Gl])


def run_one(args):
    idx, tol, seed, track_wit = args
    import wlib
    t0 = time.time()
    cfg = wlib.Config(idx)
    gI = wlib.h2x(np.eye(3) / 3)
    dI = cfg.all_word_dists(gI)
    res = {'idx': list(idx), 'tol': tol, 'seed': seed, 'maxdist_at_I3_allwords': float(dI.max()),
           'n_words_dist_gt_1e-8_at_I3': int((dI > 1e-8).sum())}
    if dI.max() > 1e-6:
        res['note'] = 'I/3 not in W by my oracle'
    rng = random.Random(seed * 1000003 + sum((i + 1) * 31 ** j for j, i in enumerate(idx)))
    S = set()
    while len(S) < 12:
        S.add(tuple(rng.randrange(3) for _ in range(cfg.m)))
    dirs = []
    best = None
    for (k, s, d) in wlib.gellmann16():
        hist = []
        conv = False
        for rnd in range(80):
            val, g, st = cfg.master(sorted(S), d)
            viol, nt = cfg.check(g, tol)
            hist.append([rnd, val, st, len(viol), len(S)])
            if not viol:
                conv = True
                break
            for dd, w in viol[:80]:
                S.add(w)
        G = wlib.x2h(g)
        ev = np.sort(np.linalg.eigvalsh(G))[::-1]
        dist = float(np.linalg.norm(G - np.eye(3) / 3))
        rec = {'k': k, 'sign': s, 'ext': val, 'converged': conv, 'rounds': len(hist), 'status': st,
               'dist_from_I3': dist, 'eig': ev.tolist(), 'g': g.tolist()}
        dirs.append(rec)
        if conv and (best is None or dist > best[0]):
            best = (dist, g, k, s)
    res['directions'] = dirs
    exts = [r['ext'] for r in dirs]
    res['max_ext'] = max(exts)
    res['all_converged'] = all(r['converged'] for r in dirs)
    res['n_cut_words'] = len(S)
    res['max_ext_converged'] = max([r['ext'] for r in dirs if r['converged']], default=None)
    if best is not None:
        dist, g, k, s = best
        dW = cfg.all_word_dists(g)
        G = wlib.x2h(g)
        ev = np.sort(np.linalg.eigvalsh(G))[::-1]
        amp = np.sqrt(np.maximum(ev, 0))
        gm = (g + gI) / 2
        dM = cfg.all_word_dists(gm)
        res['my_witness'] = {'k': k, 'sign': s, 'dist_from_I3': dist, 'eig': ev.tolist(),
                             'maxdist_allwords': float(dW.max()), 'maxdist_midpoint_allwords': float(dM.max()),
                             's1_lt_s2_plus_s3': bool(amp[0] < amp[1] + amp[2]),
                             's1_le_26_s3': bool(amp[0] <= 26 * amp[2]),
                             'margin_s2_plus_s3_minus_s1': float(amp[1] + amp[2] - amp[0]),
                             'ratio_s1_over_s3': float(amp[0] / amp[2]) if amp[2] > 0 else None}
    # re-verify the TRACK's reported witness point (if any) with my oracle, all words
    if track_wit is not None:
        Gt = mat_from_track(track_wit['G'])
        gt = wlib.h2x(Gt)
        dT = cfg.all_word_dists(gt)
        evt = np.sort(np.linalg.eigvalsh(Gt))[::-1]
        ampt = np.sqrt(np.maximum(evt, 0))
        res['track_witness_check'] = {'trace': float(np.trace(Gt).real), 'herm_err': float(np.abs(Gt - Gt.conj().T).max()),
                                      'dist_from_I3': float(np.linalg.norm(Gt - np.eye(3) / 3)),
                                      'maxdist_allwords': float(dT.max()),
                                      'n_words_dist_gt_1e-7': int((dT > 1e-7).sum()),
                                      'min_eig': float(evt[-1]),
                                      's1_lt_s2_plus_s3': bool(ampt[0] < ampt[1] + ampt[2]),
                                      's1_le_26_s3': bool(ampt[0] <= 26 * ampt[2])}
    res['calls'] = cfg.calls
    res['time'] = time.time() - t0
    return res


def main():
    jobs = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    tol = float(sys.argv[3])
    seed = int(sys.argv[4])
    procs = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    track = {}
    for line in open(TRACK_W):
        d = json.loads(line)
        track[tuple(d['idx'])] = d.get('witness')
    done = set()
    if os.path.exists(out):
        for line in open(out):
            try:
                done.add(tuple(json.loads(line)['idx']))
            except Exception:
                pass
    todo = [(j[1] if isinstance(j[0], str) else j) for j in jobs]
    todo = [tuple(t) for t in todo if tuple(t) not in done]
    args = [(t, tol, seed, track.get(tuple(t))) for t in todo]
    print('todo', len(args), 'tol', tol, 'seed', seed, flush=True)
    t0 = time.time()
    if procs > 1:
        from multiprocessing import get_context
        with get_context('spawn').Pool(procs) as P, open(out, 'a') as f:
            for r in P.imap_unordered(run_one, args):
                f.write(json.dumps(r) + '\n'); f.flush()
                print(r['idx'], 'max_ext %.3g' % r['max_ext'], 'conv', r['all_converged'], '%.1fs' % r['time'],
                      'elapsed %.0f' % (time.time() - t0), flush=True)
    else:
        with open(out, 'a') as f:
            for a in args:
                r = run_one(a)
                f.write(json.dumps(r) + '\n'); f.flush()
                print(r['idx'], 'max_ext %.3g' % r['max_ext'], 'conv', r['all_converged'], '%.1fs' % r['time'],
                      'elapsed %.0f' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
