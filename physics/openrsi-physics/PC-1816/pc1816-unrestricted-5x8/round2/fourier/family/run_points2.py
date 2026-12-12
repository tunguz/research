#!/usr/bin/env python3
"""Track F3, task 2b driver (v2): lower bounds on the number of Bob POVM
settings at points of W, for every orbit with W larger than {I/3}.

Points: I/3, and G_t = I/3 + t (G_ext - I/3) for t in TS along up to K
directions, where the G_ext are extreme points of W (maximisers of the 16
Gell-Mann support functions and of the 6 diagonal coordinate directions,
data/wclass.json), duplicates (same G, or same spectrum and support value)
removed, farthest first.  At each point:
  * G in W is re-checked (SOCP, G fixed);
  * indep_lb: greedy sets of words pairwise not jointly excludable at G
    (no Bob setting excludes two of them) -> number of settings >= |S|;
  * if indep_lb <= T(m) (and t > 0): column generation with Farley bounds
    (cgpt.run_point) for a few minutes, and an integer cover.
All numerical (Clarabel, HiGHS).  Appends to data/points2.jsonl.
"""
import argparse
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
sys.path.insert(0, HERE)

CFG = {5: dict(K=3, KD=2, TS=(0.35, 0.7, 0.98), itmax=8, cgmin=2.0),
       6: dict(K=3, KD=1, TS=(0.35, 0.7, 0.98), itmax=10, cgmin=3.0),
       7: dict(K=3, KD=1, TS=(0.5, 0.98), itmax=10, cgmin=4.0),
       4: dict(K=3, KD=1, TS=(0.35, 0.7, 0.98), itmax=8, cgmin=2.0)}


def Gfrom(spec):
    return np.array([[complex(*z) for z in row] for row in spec])


def directions(rec, K, KD=0):
    """Up to KD diagonal extreme points (symmetric points) plus the K farthest
    extreme points of W; duplicates (same G, or same spectrum) removed."""
    I3 = np.eye(3) / 3
    cand = []
    for p in rec.get('extreme_points', []):
        cand.append((p['dir'], Gfrom(p['G'])))
    for p in rec.get('diag_slice', []):
        if p['theta_deg'] % 60 == 30:
            cand.append(('D%d' % p['theta_deg'], np.diag(p['diag']).astype(complex)))
    cand.sort(key=lambda c: -np.linalg.norm(c[1] - I3))
    diag = [c for c in cand if np.linalg.norm(c[1] - np.diag(np.diag(c[1]))) < 1e-6]
    out = []

    def try_add(lab, G):
        if np.linalg.norm(G - I3) < 1e-5:
            return False
        ev = np.sort(np.linalg.eigvalsh(G))
        for _, H, ev2 in out:
            if np.linalg.norm(H - G) < 1e-4 or np.linalg.norm(ev - ev2) < 1e-5:
                return False
        out.append((lab, G, ev))
        return True
    nd = 0
    for lab, G in diag:
        if nd >= KD:
            break
        nd += try_add(lab, G)
    nf = 0
    for lab, G in cand:
        if nf >= K:
            break
        nf += try_add(lab, G)
    return [(lab, G) for lab, G, _ in out]


def job(args):
    import warnings
    warnings.filterwarnings('ignore')
    import fam_common as FC
    import run_eval as RE
    import cgpt
    nm, spec, label, t, G, conf = args
    al = FC.distinct_bases(RE.to_alice(spec))
    C = FC.Config(al)
    tgt = RE.target_for(C.m)
    tag = nm.replace(':', '_').replace('|', '-') + '_' + label
    t0 = time.time()
    with open(os.path.join(HERE, 'logs', 'pt2_%s.log' % tag), 'w') as log:
        try:
            skip = tgt if (t > 0 and not conf.get('nocg')) else -1   # at I/3 only the independent-set bound (C3 has the CG there)
            r = cgpt.run_point(C, G, minutes=conf['cgmin'], log=log, indep_tries=40, indep_tmax=conf['itmax'],
                               skip_cg_above=skip)
        except Exception as ex:  # noqa: BLE001
            import traceback
            r = {'error': repr(ex) + traceback.format_exc()[-600:]}
    G = np.asarray(G)
    ev = np.sort(np.linalg.eigvalsh((G + G.conj().T) / 2))[::-1]
    s = np.sqrt(np.maximum(ev, 0))
    r.pop('int_cover_hex', None)
    r.update({'name': nm, 'm': C.m, 'target': tgt, 'point': label, 't': t,
              'G': [[[float(z.real), float(z.imag)] for z in row] for row in G],
              'eig': [float(x) for x in ev], 's3_over_s1': float(s[2] / s[0]),
              'triangle_ok': bool(s[0] < s[1] + s[2]), 'wall': round(time.time() - t0, 1)})
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--names', default='')
    ap.add_argument('--out', default=os.path.join(HERE, 'data', 'points2.jsonl'))
    ap.add_argument('--ts', default='', help='override the t values, e.g. 0.1,0.2')
    ap.add_argument('--K', type=int, default=None)
    ap.add_argument('--KD', type=int, default=None)
    ap.add_argument('--noI', action='store_true')
    ap.add_argument('--minm', type=int, default=0)
    ap.add_argument('--maxm', type=int, default=99)
    ap.add_argument('--also-done', default='', help='comma-separated jsonl files whose points count as done')
    ap.add_argument('--reverse', action='store_true')
    ap.add_argument('--nocg', action='store_true', help='independent-set bound only')
    ap.add_argument('--itmax', type=float, default=None)
    args = ap.parse_args()
    wc = json.load(open(os.path.join(HERE, 'data', 'wclass.json')))
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(HERE, 'data', f))):
            specs[c['name']] = c['alice']
    names = [n for n in args.names.split(',') if n] or [n for n, r in wc.items() if r.get('W_type') == 'larger than {I/3}']
    # risk order: m = 7 first, then 6, then 5
    names = [n for n in names if args.minm <= wc[n]['m'] <= args.maxm]
    names.sort(key=lambda n: -wc[n]['m'])
    if args.reverse:
        names = names[::-1]
    done = set()
    for fn in [args.out] + [x for x in args.also_done.split(',') if x]:
        if os.path.exists(fn):
            for line in open(fn):
                try:
                    r = json.loads(line)
                except Exception:  # noqa: BLE001
                    continue
                done.add((r['name'], r['point']))
    jobs = []
    I3 = np.eye(3, dtype=complex) / 3
    for nm in names:
        rec = wc[nm]
        conf = dict(CFG[rec['m']])
        if args.ts:
            conf['TS'] = tuple(float(x) for x in args.ts.split(','))
        if args.K is not None:
            conf['K'] = args.K
        if args.KD is not None:
            conf['KD'] = args.KD
        if args.itmax is not None:
            conf['itmax'] = args.itmax
        conf['nocg'] = bool(args.nocg)
        pts = [] if args.noI else [('I3', 0.0, I3)]
        for lab, Ge in directions(rec, conf['K'], conf['KD']):
            for t in conf['TS']:
                pts.append(('%s_t%.2f' % (lab, t), t, I3 + t * (Ge - I3)))
        for label, t, G in pts:
            if (nm, label) not in done:
                jobs.append((nm, specs[nm], label, t, G, conf))
    # interleave: points of one orbit spread over workers, far points first within an orbit
    print('jobs', len(jobs), flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    t0 = time.time()
    with ctx.Pool(args.procs) as P, open(args.out, 'a') as f:
        for r in P.imap_unordered(job, jobs, chunksize=1):
            f.write(json.dumps(r) + '\n')
            f.flush()
            print('%.0fs' % (time.time() - t0), r['name'], r['point'], 'eig', np.round(r['eig'], 4).tolist(),
                  'indep', r.get('indep_lb'), 'lb %.3f' % r.get('best_lb', float('nan')), 'cg_skipped', r.get('cg_skipped'),
                  'complete', r.get('complete'), 'int', r.get('int_upper'), 'unexc', r.get('unexcludable_at_G'),
                  '%.0fs' % r.get('wall', 0), r.get('error', '')[:300], flush=True)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    main()
