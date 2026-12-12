#!/usr/bin/env python3
"""Deeper analysis of a flagged point (track N, step 3).

Recomputes the robust argmax point G* of wcover.py for (lib, idx) (box of W
intersected with the top-40 active words, centre weights from G = I), checks
G* in W with a margin (word_margin), then runs column generation at G* for a
long time: Farley lower bound (valid), restricted-LP upper bound (all
columns are feasible at G*), and an integer cover over the generated columns
(MILP; an upper bound on the number of Bob POVM settings at G*).
NUMERICAL.  Usage: probe_flag.py lib i,j,k,... [seconds]
Output: results/probe_<lib>_<idx>.json
"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402
import wcover  # noqa: E402
from cover import milp_min_cover, popcount  # noqa: E402


def cpx(G):
    return [[[float(z.real), float(z.imag)] for z in row] for row in G]


def main():
    lib, idx = sys.argv[1], [int(t) for t in sys.argv[2].split(',')]
    secs = float(sys.argv[3]) if len(sys.argv) > 3 else 900
    tag = '%s_%s' % (lib, '-'.join(map(str, idx)))
    logf = open(os.path.join(HERE, 'logs', 'probe_%s.log' % tag), 'w')
    rec_in = None
    for l in open(os.path.join(HERE, 'results', 'classify.jsonl')):
        r = json.loads(l)
        if r['lib'] == lib and r['idx'] == idx:
            rec_in = r
    al = core.alice_from(lib, idx)
    geo = core.Geo(al)
    C = PC.Config(al)
    nb = len(C.words)
    T = 44 // len(idx)
    out = {'lib': lib, 'idx': idx, 'T': T}
    cone = FG.FastCone(C, G=np.eye(3))
    res = FG.run_cg(C, cone, seconds=300, seed_proj=True)
    colsI = res.pop('cols')
    val, muI = PC.lp_dual(colsI, nb)
    out['cover_I'] = res['best_lb']
    act, sc = wcover.active_words(geo, rec_in, topk=40)
    sup = rec_in['supports']
    L = core.gellmann()
    box = [(L[k], -sup[2 * k + 1] - 1e-7, sup[2 * k] + 1e-7) for k in range(8)]
    rc = FG.FastCone(C, box=box, wgeo=geo, wwords=act)
    best, bestT, U, nodes, exact = FG.price_deadline(C, muI, rc, 10 ** 7, deadline=time.time() + 120)
    out['robust'] = {'best': best, 'U': U, 'exact': exact}
    Gs = rc.solve_G(bestT[1])
    Gs = (Gs + Gs.conj().T) / 2
    Gs = Gs / np.trace(Gs).real
    out['G_star'] = cpx(Gs)
    out['G_star_schmidt'] = core.schmidt_info(Gs)
    margins = [core.word_margin(geo, Gs, wi)[0] for wi in range(nb)]
    out['G_star_min_word_margin'] = float(min(margins))
    out['G_star_n_negative_margin_lt_-1e-7'] = int(sum(1 for x in margins if x < -1e-7))
    print(json.dumps({k: v for k, v in out.items() if k != 'G_star'}), file=logf, flush=True)
    cone = FG.FastCone(C, G=Gs)
    res = FG.run_cg(C, cone, seconds=secs, init_cols=colsI, filter_seeds=True, mu0=muI, node_budget=10 ** 7, log=logf)
    cols = res.pop('cols')
    out['cg_at_G_star'] = {k: v for k, v in res.items() if k != 'hist_tail'}
    out['cg_hist_tail'] = res['hist_tail']
    # integer cover over generated columns (all feasible at G*: seeds were filtered, the rest come from pricing)
    k, sol = milp_min_cover(cols, nb, time_limit=120)
    out['int_cover_upper_from_columns'] = k
    out['int_cover_sizes'] = None if sol is None else sorted((popcount(x) for x in sol), reverse=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'probe_%s.json' % tag), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'G_star'}), file=logf, flush=True)


if __name__ == '__main__':
    main()
