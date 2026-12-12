#!/usr/bin/env python3
"""Re-run of track N's SCS cross-check (crosscheck_scs.py job function, same SOCP data
from core.solve_W, SCS solver) on (a) the 97 configurations of the track's sample,
(b) a FRESH random sample of W-empty configurations not in the track's sample, and
(c) the unresolved orbit e57 [10,11,12,14,16,19].  Compares with the CURRENT
classify.jsonl (Clarabel).  Writes only into this folder.  NUMERICAL.
Usage: my_crosscheck_scs.py [nfresh] [--unresolved]"""
import json
import os
import random
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TRACK)
import core  # noqa: E402


def job(r, tag):
    t0 = time.time()
    geo = core.Geo(core.alice_from(r['lib'], r['idx']))
    out = {'lib': r['lib'], 'idx': r['idx'], 'clarabel_W': r['W'], 'sample': tag}
    if r['W'] == 'empty':
        s = core.solve_W(geo, objective='feas', solver='scs')
        out['scs_status'] = s['status']
        out['agree'] = s['status'] in ('infeasible', 'infeasible_inaccurate')
    else:
        sups = []
        for D in core.gellmann():
            for sg in (1, -1):
                s = core.solve_W(geo, objective='support', D=sg * D, solver='scs')
                sups.append(s.get('value'))
        out['scs_supports'] = sups
        out['n_scs_none'] = sum(1 for x in sups if x is None)
        ok = [x for x in sups if x is not None]
        out['scs_max_abs_support'] = max(abs(x) for x in ok) if ok else None
        cl = r['supports']
        diffs = [a - b for a, b in zip(sups, cl) if a is not None and b is not None]
        out['max_diff_vs_clarabel'] = max(abs(d) for d in diffs)
        out['max_scs_minus_clarabel'] = max(diffs)
        out['agree_1e-3'] = ((out['scs_max_abs_support'] is not None and out['scs_max_abs_support'] < 1e-3) == (r['W'] == 'I3'))
        out['agree_1e-6'] = ((out['scs_max_abs_support'] is not None and out['scs_max_abs_support'] < 1e-6) == (r['W'] == 'I3'))
        out['agree'] = out['agree_1e-3']
    out['time'] = round(time.time() - t0, 1)
    return out


def main():
    nfresh = int(sys.argv[1]) if len(sys.argv) > 1 and not sys.argv[1].startswith('--') else 30
    recs = {(r['lib'], tuple(r['idx'])): r for r in map(json.loads, open(os.path.join(TRACK, 'results', 'classify.jsonl')))}
    outp = os.path.join(OUT, 'results', 'scs_rerun.jsonl')
    if '--unresolved' in sys.argv:
        r = recs[('e57', (10, 11, 12, 14, 16, 19))]
        o = job(r, 'unresolved')
        o['clarabel_supports'] = r['supports']
        with open(outp, 'a') as f:
            f.write(json.dumps(o) + '\n')
        print(json.dumps(o), flush=True)
        return
    track = [json.loads(l) for l in open(os.path.join(TRACK, 'results', 'crosscheck_scs.jsonl'))]
    sample = []
    for t in track:
        r = recs[(t['lib'], tuple(t['idx']))]
        if r['W'] != t['clarabel_W']:
            print('CLASS CHANGED', t['lib'], t['idx'], t['clarabel_W'], r['W'], flush=True)
        sample.append((r, 'track'))
    seen = set((t['lib'], tuple(t['idx'])) for t in track)
    em = [r for k, r in recs.items() if r['W'] == 'empty' and k not in seen]
    rng = random.Random(777)
    sample += [(r, 'fresh') for r in rng.sample(em, nfresh)]
    with open(outp, 'w') as f:
        for r, tag in sample:
            o = job(r, tag)
            f.write(json.dumps(o) + '\n')
            f.flush()
            print(o['lib'], o['idx'], o['clarabel_W'], o.get('scs_status'), o.get('scs_max_abs_support'), o.get('max_diff_vs_clarabel'), o['agree'], o['time'], flush=True)


if __name__ == '__main__':
    main()
