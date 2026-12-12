"""Stronger greedy (independent certified pair test, 25 s per point) at F3's tested points
with margin <= 2 (indep_lb - T(m) <= 2), to see whether the small margins are artefacts of
F3's single greedy try (indep_tries = 1 at the near-I probes)."""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import probe as PR
import pairverify as PV

if __name__ == '__main__':
    import multiprocessing as mp
    for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
        os.environ[k] = '1'
    marg = json.load(open(os.path.join(HERE, 'point_margins.json')))
    tight = [m for m in marg if m['indep_lb'] - m['T'] <= 2]
    recs = {}
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for l in open(os.path.join(PV.F3, 'data', fn)):
            r = json.loads(l)
            recs[(r['name'], r['point'], fn)] = r
    jobs = []
    for m in tight:
        r = recs[(m['name'], m['point'], m['src'])]
        jobs.append((m['name'], m['point'], r['G'], 25.0, 5))
    out = []
    with mp.get_context('spawn').Pool(2) as pool:
        for o in pool.imap_unordered(PR.job, jobs):
            o['f3_indep_lb'] = [m['indep_lb'] for m in tight if m['name'] == o['name'] and m['point'] == o['point']][0]
            print('%-36s %-20s F3 indep %d -> independent greedy %d (T 6), tries %d' % (o['name'], o['point'], o['f3_indep_lb'], o['bound'], o['tries']), flush=True)
            out.append(o)
    json.dump(out, open(os.path.join(HERE, 'tightgreedy.json'), 'w'), indent=1)
