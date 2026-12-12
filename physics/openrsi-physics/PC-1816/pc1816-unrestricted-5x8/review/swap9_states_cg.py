#!/usr/bin/env python3
"""Nine-basis configuration at non-maximally entangled diagonal states: fractional and integer POVM cover, with the
round-two engine (round2/anystate/fastcg.py: SOCP feasibility, best-first pricing, Farley bounds).
The G = I columns are re-tested at G and only the attainable ones seed the master (filter_seeds=True); at G != I
that leaves just the standard measurement, so the master really starts from 193.
Usage: swap9_states_cg.py [PROCS]     env SECS = seconds per point (default 400)
Output: results/swap9_states_cg.jsonl.  'complete' = pricing exact at the end, so farley_lb is the fractional cover.
Each point is first checked to lie in W (every word excludable); points outside W are reported and skipped.
NUMERICAL, point samples."""
import common
import json
import multiprocessing as mp
import os
import sys
import time

SECS = float(os.environ.get('SECS', '400'))
PTS = [(1 / 3, 1 / 3, 1 / 3), (0.4, 0.2, 0.4), (0.41, 0.18, 0.41), (0.38, 0.24, 0.38), (0.36, 0.28, 0.36),
       (0.345, 0.31, 0.345), (0.33, 0.34, 0.33), (0.3, 0.4, 0.3), (0.29, 0.42, 0.29), (0.42, 0.22, 0.36)]


def job(g):
    import numpy as np
    import core
    import fastcg as FG
    import povm_check as PC
    from cover import milp_min_cover
    t0 = time.time()
    alice = core.alice_from('e57', common.NINE)
    # the point must lie in W: otherwise some word is never excluded, the true cover is infinite, and a finite
    # value would come from unattainable singleton columns (HANDOFF.md, section 6)
    geo = core.Geo(alice)
    Gt = np.diag(g).astype(complex)
    if not all(core.word_test(geo, Gt, wi)[0] for wi in range(geo.nw)):
        return {'g': [round(float(x), 4) for x in g], 'in_W': False, 'sec': round(time.time() - t0, 1)}
    C = PC.Config(alice)
    nb = len(C.words)
    rI = FG.run_cg(C, FG.FastCone(C, G=np.eye(3)), seconds=120, seed_proj=True)
    colsI = rI.pop('cols')
    _, muI = PC.lp_dual(colsI, nb)
    cone = FG.FastCone(C, G=np.diag(g).astype(complex))
    r = FG.run_cg(C, cone, seconds=SECS, max_iter=5000, init_cols=colsI, filter_seeds=True, mu0=muI, node_budget=20000)
    cols = r.pop('cols')
    k, _sol = milp_min_cover(cols, nb, time_limit=90)
    return {'g': [round(float(x), 4) for x in g], 'in_W': True, 'cover_I': rI['best_lb'], 'farley_lb': round(r['best_lb'], 4),
            'complete': r['complete'], 'lp_restricted': round(r['lp_restricted'], 4), 'iters': r['iters'],
            'cols_nontrivial': sum(1 for c in cols if common.popcount(c) > 1), 'seeds_feasible': r['n_seeds_feasible'],
            'int_cover_from_columns': k, 'sec': round(time.time() - t0, 1)}


if __name__ == '__main__':
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    with open(os.path.join(common.RES, 'swap9_states_cg.jsonl'), 'w') as out, mp.Pool(procs) as pool:
        for r in pool.imap_unordered(job, PTS):
            out.write(json.dumps(r) + '\n')
            out.flush()
            print(r, flush=True)
