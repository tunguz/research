#!/usr/bin/env python3
"""Track F3, task 2b driver: fractional covers at well-spread points of W for
every orbit whose W is larger than {I/3} (from data/wclass.json).

Points per orbit (each pulled 2% toward I/3, G' = 0.98 G + 0.02 I/3, so that
it lies in W away from the numerically delicate boundary):
  D*  vertices of the diagonal slice W_diag in the six coordinate directions
      (max/min of each diagonal entry), duplicates removed;
  O*  up to NOFF extreme points of W in off-diagonal Gell-Mann directions,
      those farthest from I/3 first, duplicates removed;
  M   the midpoint between I/3 and the farthest extreme point.
Results are appended to data/points.jsonl (resumable).  Numerical.
Usage: run_points.py [--procs 2] [--names a,b] [--noff 3] [--only-diag]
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

MINUTES = {4: 3.0, 5: 3.0, 6: 4.0, 7: 6.0}


def Gfrom(spec):
    return np.array([[complex(*z) for z in row] for row in spec])


def points_for(rec, noff=3):
    I3 = np.eye(3) / 3
    pts = []

    def add(label, G):
        G = 0.98 * G + 0.02 * I3
        for _, H in pts:
            if np.linalg.norm(H - G) < 1e-4:
                return
        pts.append((label, G))
    # diagonal slice: coordinate directions are theta = 30, 90, ..., 330 degrees
    for p in rec.get('diag_slice', []):
        if p['theta_deg'] % 60 == 30:
            add('D%d' % p['theta_deg'], np.diag(p['diag']).astype(complex))
    ext = sorted(rec.get('extreme_points', []), key=lambda p: -p['dist_I3'])
    k = 0
    for p in ext:
        G = Gfrom(p['G'])
        if np.linalg.norm(G - np.diag(np.diag(G))) < 1e-6:
            continue
        n0 = len(pts)
        add('O_' + p['dir'], G)
        if len(pts) > n0:
            k += 1
        if k >= noff:
            break
    if ext:
        add('M_' + ext[0]['dir'], 0.5 * Gfrom(ext[0]['G']) + 0.5 * I3)
    return pts


def job(args):
    import warnings
    warnings.filterwarnings('ignore')
    import fam_common as FC
    import run_eval as RE
    import cgpt
    nm, spec, label, G, minutes = args
    al = FC.distinct_bases(RE.to_alice(spec))
    C = FC.Config(al)
    tag = nm.replace(':', '_').replace('|', '-') + '_' + label
    with open(os.path.join(HERE, 'logs', 'pt_%s.log' % tag), 'w') as log:
        try:
            r = cgpt.run_point(C, G, minutes=minutes, log=log)
        except Exception as ex:  # noqa: BLE001
            import traceback
            r = {'error': repr(ex) + traceback.format_exc()[-600:]}
    G = np.asarray(G)
    ev = np.sort(np.linalg.eigvalsh((G + G.conj().T) / 2))[::-1]
    r.update({'name': nm, 'm': C.m, 'target': RE.target_for(C.m), 'point': label,
              'G': [[[float(z.real), float(z.imag)] for z in row] for row in G],
              'eig': [float(x) for x in ev], 'minutes_cap': minutes})
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--names', default='')
    ap.add_argument('--noff', type=int, default=3)
    ap.add_argument('--only-diag', action='store_true')
    ap.add_argument('--out', default=os.path.join(HERE, 'data', 'points.jsonl'))
    args = ap.parse_args()
    wc = json.load(open(os.path.join(HERE, 'data', 'wclass.json')))
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(HERE, 'data', f))):
            specs[c['name']] = c['alice']
    names = [n for n in args.names.split(',') if n] or [n for n, r in wc.items() if r.get('W_type') == 'larger than {I/3}']
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            r = json.loads(line)
            done.add((r['name'], r['point']))
    jobs = []
    for nm in names:
        rec = wc[nm]
        for label, G in points_for(rec, args.noff):
            if args.only_diag and not label.startswith('D'):
                continue
            if (nm, label) in done:
                continue
            jobs.append((nm, specs[nm], label, G, MINUTES[rec['m']]))
    print('jobs', len(jobs), flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    t0 = time.time()
    with ctx.Pool(args.procs) as P, open(args.out, 'a') as f:
        for r in P.imap_unordered(job, jobs, chunksize=1):
            r2 = {k: v for k, v in r.items()}
            f.write(json.dumps(r2) + '\n')
            f.flush()
            print('%.0fs' % (time.time() - t0), r['name'], r['point'], 'eig', np.round(r['eig'], 4).tolist(),
                  'lb %.3f' % r.get('best_lb', float('nan')), 'complete', r.get('complete'),
                  'int', r.get('int_upper'), 'unexc', r.get('unexcludable_at_G'), r.get('error', '')[:200], flush=True)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    main()
