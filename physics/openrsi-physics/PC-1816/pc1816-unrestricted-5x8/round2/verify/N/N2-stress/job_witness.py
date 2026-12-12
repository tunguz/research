#!/usr/bin/env python3
"""Attack on a thin robust bound: take the heaviest robust column of the
deciding round (dump from rcg_dump.py), find a point G of the TRUE W (all
word constraints) where that column is feasible, and compute the fractional
cover AT G by column generation with the generous fixed-G cone test (seeded by
the G = I columns that are feasible at G), plus an integer cover (MILP over
the generated columns).  The robust bound claims every G in W has fractional
cover >= robust lb; a converged value below it would refute the bound, and an
integer cover <= T would be a candidate counterexample.  Also runs the same
at the support-function maximizers saved in classify.jsonl.
Usage: job_witness.py dumpfile [npoints]  -> witness_<tag>.json"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stress_lib as SL  # noqa: E402
import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402
from cover import milp_min_cover  # noqa: E402


def main():
    fn = sys.argv[1]
    npts = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    tag = os.path.basename(fn)[5:-6]
    lib, rest = tag.split('_', 1)
    idx = [int(t) for t in rest.split('_')[0].split('-')]
    recs = [json.loads(l) for l in open(fn)]
    rounds = [r for r in recs if 'mu' in r]
    dec = max(rounds, key=lambda r: r['lb'])
    T = 44 // len(idx)
    al = core.alice_from(lib, idx)
    geo = core.Geo(al)
    C = PC.Config(al)
    nb = len(C.words)
    L = core.gellmann()
    box = [(L[k], lo, hi) for k, (lo, hi) in enumerate(dec['box'])]
    cls = None
    for l in open(os.path.join(SL.ANY, 'results', 'classify.jsonl')):
        r = json.loads(l)
        if r['lib'] == lib and r['idx'] == idx:
            cls = r
    # G = I columns
    coneI = FG.FastCone(C, G=np.eye(3))
    resI = FG.run_cg(C, coneI, seconds=300, seed_proj=True)
    colsI = resI.pop('cols')
    pts = []
    # witness points of the heaviest columns of the improving rounds
    gt = SL.GenCone(C, box=box, cuts=[], wgeo=geo, wwords=list(range(nb)), eps=1e-6)
    for r in sorted(rounds, key=lambda r: -r['lb'])[:npts]:
        if r.get('bestT') is None:
            continue
        E = int(r['bestT'][1])
        idxE = [g for g in range(len(gt.masks)) if (E >> g) & 1]
        d, G = gt._solve([g for g in idxE if g < gt.nl], [g - gt.nl for g in idxE if g >= gt.nl], want_G=True)
        G = (G + G.conj().T) / 2
        G = G / np.trace(G).real
        pts.append(('witness_lb%.3f_w%.3f' % (r['lb'], r['best']), G, float(d)))
    for k, P in enumerate(cls.get('extreme_points') or []):
        if P is None or len(pts) >= 2 * npts:
            continue
        G = np.array([[complex(*z) for z in row] for row in P])
        pts.append(('support_max_%d' % k, G / np.trace(G).real, 0.0))
    out = {'lib': lib, 'idx': idx, 'T': T, 'robust_lb_claimed': dec['lb'], 'points': []}
    for name, G, d in pts:
        t = time.time()
        inW = all(core.word_test(geo, G, wi)[0] for wi in range(nb))
        cone = SL.GenCone(C, G=G, eps=1e-6)
        res = FG.run_cg(C, cone, seconds=240, init_cols=colsI, filter_seeds=True, node_budget=20000)
        cols = res.pop('cols')
        kint = None
        try:
            kint, _ = milp_min_cover(cols, nb, time_limit=60)
        except Exception as e:  # noqa
            kint = repr(e)
        rec = {'point': name, 'dist_column_to_W': d, 'in_W_by_word_tests': bool(inW), 'eig': sorted(np.linalg.eigvalsh(G).tolist()),
               'farley_lb': res['best_lb'], 'lp_restricted': res['lp_restricted'], 'complete': res['complete'],
               'iters': res['iters'], 'integer_cover_with_generated_columns': kint, 'n_seeds_feasible': res['n_seeds_feasible'],
               'time': round(time.time() - t, 1)}
        out['points'].append(rec)
        print(json.dumps(rec), flush=True)
        json.dump(out, open(os.path.join(HERE, 'witness_%s.json' % tag), 'w'), indent=1)


if __name__ == '__main__':
    main()
