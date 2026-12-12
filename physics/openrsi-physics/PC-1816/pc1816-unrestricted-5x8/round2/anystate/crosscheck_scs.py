#!/usr/bin/env python3
"""Cross-check of the Clarabel W classification with SCS (same SOCP data,
different algorithm).  Sample: every configuration with W = {I/3} or W
larger (support functions in 16 directions; W = {I/3} iff all ~0), and a
random sample of W-empty configurations (feasibility status).  NUMERICAL.
Output: results/crosscheck_scs.jsonl"""
import json
import os
import random
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def job(r):
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
        os.environ[v] = '1'
    import numpy as np
    import core
    t0 = time.time()
    geo = core.Geo(core.alice_from(r['lib'], r['idx']))
    out = {'lib': r['lib'], 'idx': r['idx'], 'clarabel_W': r['W']}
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
        ok = [x for x in sups if x is not None]
        out['scs_max_abs_support'] = max(abs(x) for x in ok) if ok else None
        cl = r['supports']
        out['max_diff_vs_clarabel'] = max(abs(a - b) for a, b in zip(sups, cl) if a is not None and b is not None)
        scs_I3 = out['scs_max_abs_support'] is not None and out['scs_max_abs_support'] < 1e-3
        out['agree'] = (scs_I3 == (r['W'] == 'I3'))
    out['time'] = round(time.time() - t0, 1)
    return out


def main():
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    nsample = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    recs = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'classify.jsonl'))]
    ne = [r for r in recs if r['W'] != 'empty']
    em = [r for r in recs if r['W'] == 'empty']
    rng = random.Random(2026)
    # all five-basis non-empty, the 15 six-basis W = {I/3} with few words first, 8 six-basis 'larger'
    ne5 = [r for r in ne if r['m'] == 5]
    ne6 = [r for r in ne if r['m'] == 6]
    i3 = [r for r in ne6 if r['W'] == 'I3']
    lg = [r for r in ne6 if r['W'] != 'I3']
    sample = ne5 + rng.sample(i3, min(6, len(i3))) + rng.sample(lg, min(6, len(lg))) + rng.sample(em, nsample)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    outp = os.path.join(HERE, 'results', 'crosscheck_scs.jsonl')
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            o = json.loads(l)
            done.add((o['lib'], tuple(o['idx'])))
    sample = [r for r in sample if (r['lib'], tuple(r['idx'])) not in done]
    with open(outp, 'a') as f, ctx.Pool(procs) as P:
        for o in P.imap_unordered(job, sample):
            f.write(json.dumps(o) + '\n')
            f.flush()
            print(o['lib'], o['idx'], o['clarabel_W'], o.get('scs_status'), o.get('scs_max_abs_support'), o['agree'], o['time'], flush=True)


if __name__ == '__main__':
    main()
