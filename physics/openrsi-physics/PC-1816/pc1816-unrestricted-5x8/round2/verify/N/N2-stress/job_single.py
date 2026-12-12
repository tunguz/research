#!/usr/bin/env python3
"""Generous re-check of track N's single-round robust bounds (wcover.py):
recompute the centre (G = I) column generation with track N's FastCone
(deterministic; same options: seconds 300, seed_proj, node budget 20000),
take the centre weights mu, and re-price over W' = padded Gell-Mann box +
the top-40 active words with the GENEROUS distance test.
Usage: job_single.py lib i,j,.. [lib i,j,.. ...]  -> single_generous.jsonl"""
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
import wcover  # noqa: E402


def main():
    args = sys.argv[1:]
    cls = {}
    for l in open(os.path.join(SL.ANY, 'results', 'classify.jsonl')):
        r = json.loads(l)
        cls[(r['lib'], tuple(r['idx']))] = r
    out = open(os.path.join(HERE, 'single_generous.jsonl'), 'a')
    for a in range(0, len(args), 2):
        lib, idx = args[a], [int(t) for t in args[a + 1].split(',')]
        rec_in = cls[(lib, tuple(idx))]
        t = time.time()
        al = core.alice_from(lib, idx)
        geo = core.Geo(al)
        C = PC.Config(al)
        nb = len(C.words)
        cone = FG.FastCone(C, G=np.eye(3) / 3)
        res = FG.run_cg(C, cone, seconds=300, seed_proj=True, node_budget=20000)
        cols = res.pop('cols')
        val, mu = PC.lp_dual(cols, nb)
        act, sc = wcover.active_words(geo, rec_in, topk=40)
        sup = rec_in['supports']
        L = core.gellmann()
        box = [(L[k], -sup[2 * k + 1] - 1e-7, sup[2 * k] + 1e-7) for k in range(8)]
        # track N's own single-round number (FastCone) for comparison
        fc = FG.FastCone(C, box=box, wgeo=geo, wwords=act)
        b1, _, U1, n1, e1 = FG.price_deadline(C, mu, fc, 3000, deadline=time.time() + 120)
        gc = SL.GenCone(C, box=box, wgeo=geo, wwords=act, eps=1e-6)
        best, bestT, U, nodes, exact = SL.price(C, mu, gc, deadline=time.time() + 400)
        rec = {'lib': lib, 'idx': idx, 'T': 44 // len(idx), 'centre_lp': float(val), 'sum_mu': float(mu.sum()),
               'centre_complete': res['complete'],
               'trackN_U': float(U1), 'trackN_exact': bool(e1), 'trackN_lb': float(mu.sum() / max(1.0, U1)),
               'generous_best': float(best), 'generous_U': float(U), 'generous_exact': bool(exact),
               'generous_lb': float(mu.sum() / max(1.0, U)), 'nodes': nodes, 'status_count': gc.status_count,
               'n_borderline_accepted': sum(1 for v in gc.dist.values() if 0 < v <= gc.eps),
               'time': round(time.time() - t, 1)}
        print(json.dumps(rec), file=out, flush=True)


if __name__ == '__main__':
    main()
