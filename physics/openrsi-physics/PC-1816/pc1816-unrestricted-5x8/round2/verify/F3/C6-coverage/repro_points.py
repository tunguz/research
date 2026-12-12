#!/usr/bin/env python3
"""C6 reproducibility check: re-run the track's own point routine
(cgpt.run_point with the run_points2 settings: seed 0, 40 greedy tries,
time cap 10 s after the first try, CG skipped) at four key points and compare
with the stored records (indep_lb and the independent set itself).
Nothing is written into the track's folder (python -B; output here).
"""
import json
import os
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
OUT = os.path.dirname(os.path.abspath(__file__))
POINTS = [('mubF6_s6:000|001|002|004|010|011', 'D210_t0.10'),
          ('mubF6_s6:000|001|002|010|011|015', 'D210_t0.20'),
          ('mubF6_s6:000|001|002|004|010|013', 'D150_t0.10'),
          ('mubF6_s6:000|001|002|010|011|015', 'D210_t0.50')]


def job(args):
    os.environ['OMP_NUM_THREADS'] = '1'
    sys.path.insert(0, os.path.join(FAM, 'lib'))
    sys.path.insert(0, FAM)
    import fam_common as FC
    import run_eval as RE
    import cgpt
    nm, pt, spec, G, stored = args
    al = FC.distinct_bases(RE.to_alice(spec))
    C = FC.Config(al)
    t0 = time.time()
    r = cgpt.run_point(C, np.asarray(G), minutes=1.0, indep_tries=40, indep_tmax=10.0, skip_cg_above=-1)
    S = r.get('indep_set') or []
    return {'name': nm, 'point': pt, 'stored_indep_lb': stored['indep_lb'], 'rerun_indep_lb': r.get('indep_lb'),
            'stored_tries': stored.get('indep_tries'), 'rerun_tries': r.get('indep_tries'),
            'same_set': sorted(S) == sorted(stored['indep_set']),
            'rerun_G_in_W_socp': r.get('G_in_W_socp'), 'time': round(time.time() - t0, 1)}


def main():
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(FAM, 'data', f))):
            specs[c['name']] = c['alice']
    recs = {}
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for line in open(os.path.join(FAM, 'data', fn)):
            r = json.loads(line)
            recs.setdefault((r['name'], r['point']), r)
    jobs = []
    for nm, pt in POINTS:
        r = recs[(nm, pt)]
        G = np.array([[complex(*z) for z in row] for row in r['G']])
        jobs.append((nm, pt, specs[nm], G, r))
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    out = []
    with ctx.Pool(2) as P:
        for res in P.imap_unordered(job, jobs):
            out.append(res)
            print(res, flush=True)
            json.dump(out, open(os.path.join(OUT, 'repro_points.json'), 'w'), indent=1)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    main()
