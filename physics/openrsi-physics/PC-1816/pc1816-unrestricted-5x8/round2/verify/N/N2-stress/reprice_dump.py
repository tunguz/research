#!/usr/bin/env python3
"""Re-price the deciding round of a dumped robust column generation run
(rcg_dump.py) with the GENEROUS distance test over the same W'' (padded
Gell-Mann box + the same linear cuts), and report the Farley bound
sum(mu)/max(1,U).  Then, for the heaviest generous set, check whether it is
feasible at some G in the TRUE W (all word constraints).
Usage: reprice_dump.py dumpfile [eps]  -> reprice_<tag>.json"""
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
import povm_check as PC  # noqa: E402


def main():
    fn = sys.argv[1]
    eps = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-6
    tag = os.path.basename(fn)[5:-6]
    lib, rest = tag.split('_', 1)
    idx = [int(t) for t in rest.split('_')[0].split('-')]
    recs = [json.loads(l) for l in open(fn)]
    rounds = [r for r in recs if 'mu' in r]
    dec = max(rounds, key=lambda r: r['lb'])
    al = core.alice_from(lib, idx)
    geo = core.Geo(al)
    C = PC.Config(al)
    L = core.gellmann()
    box = [(L[k], lo, hi) for k, (lo, hi) in enumerate(dec['box'])]
    cuts = [np.array(c) for c in dec['cuts']]
    mu = np.array(dec['mu'])
    out = {'lib': lib, 'idx': idx, 'eps': eps, 'deciding_round': {k: dec[k] for k in ('lp', 'best', 'U', 'exact', 'lb', 'nlincuts', 't')}}
    # validity of every linear cut: c . vec(G) = tr(H G) >= -1e-8 must hold on all of W.
    # quick test: H in K(w)^* for some word w (compressions to all planes PSD); else SOCP min over W.
    worst_quick, n_bad_quick, socp_min = [], 0, []
    for c in cuts:
        H = core.hmat(c / core.DW)
        bestw = -np.inf
        for w in geo.words:
            v = min(np.linalg.eigvalsh(geo.U[(x, w[x])].conj().T @ H @ geo.U[(x, w[x])])[0] for x in range(geo.m))
            bestw = max(bestw, v)
        worst_quick.append(float(bestw))
        if bestw < -1e-9:
            n_bad_quick += 1
            r = core.solve_W(geo, objective='support', D=-H)
            socp_min.append(None if r['status'] not in core.SOLVED else float(-r['value']))
    out['cut_validity'] = {'n_cuts': len(cuts), 'min_over_cuts_of_best_word_compression_eig': min(worst_quick) if worst_quick else None,
                           'n_not_in_any_Kw_dual': n_bad_quick, 'socp_min_trHG_over_W_for_those': socp_min}
    print(json.dumps(out['cut_validity']), flush=True)
    t = time.time()
    gc = SL.GenCone(C, box=box, cuts=cuts, wgeo=geo, wwords=dec.get('wwords', []), eps=eps, pad=1e-7)
    best, bestT, U, nodes, exact = SL.price(C, mu, gc, deadline=time.time() + 1500)
    out['generous'] = {'best': float(best), 'U': float(U), 'exact': bool(exact), 'nodes': nodes, 'nsolve': gc.nsolve,
                       'farley_lb': float(mu.sum() / max(1.0, U)), 'sum_mu': float(mu.sum()),
                       'status_count': gc.status_count,
                       'n_borderline_accepted': sum(1 for v in gc.dist.values() if 0 < v <= eps),
                       'bestT_words': None if bestT is None else list(bestT[0]), 'time': round(time.time() - t, 1)}
    print(json.dumps(out['generous']), flush=True)
    if bestT is not None and best > dec['best'] + 1e-9:
        # is the heaviest generous set feasible at a point of the TRUE W?
        gt = SL.GenCone(C, box=box, cuts=[], wgeo=geo, wwords=list(range(len(C.words))), eps=eps, pad=1e-7)
        d = gt.distance(bestT[1])
        out['heaviest_generous_set_true_W_distance'] = d
    json.dump(out, open(os.path.join(HERE, 'reprice_%s.json' % tag), 'w'), indent=1)


if __name__ == '__main__':
    main()
