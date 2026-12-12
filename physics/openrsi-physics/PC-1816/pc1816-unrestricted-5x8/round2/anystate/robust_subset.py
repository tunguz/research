#!/usr/bin/env python3
"""Robust column generation on a random WORD SUBSET S (track N, step 3).

Any game must exclude every word of S, so the fractional cover of S with all
word sets excludable at SOME G in W'' (outer approximation of W: Gell-Mann
box of W, the top-40 active words, plus lazy word cuts at every witness that
falls outside W) is a lower bound on the number of Bob settings at every
state; so is the Farley bound sum(mu)/max(1,U) of every round.  Used when the
full-word robust CG is too slow (no good seed columns, e.g. when I/3 is not
in W).  NUMERICAL.
Usage: robust_subset.py lib i,j,... k seed [seconds]
Output: results/robsub_<lib>_<idx>_k<k>_s<seed>.json
"""
import json
import os
import random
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
from cover import maximal_masks  # noqa: E402


def main():
    lib, idx = sys.argv[1], [int(t) for t in sys.argv[2].split(',')]
    k, seed = int(sys.argv[3]), int(sys.argv[4])
    secs = float(sys.argv[5]) if len(sys.argv) > 5 else 600
    topk = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    tag = '%s_%s_k%d_s%d' % (lib, '-'.join(map(str, idx)), k, seed) + ('' if topk == 40 else '_a%d' % topk)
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
    S = sorted(random.Random(seed).sample(range(nb), min(k, nb)))
    pos = {w: j for j, w in enumerate(S)}

    def proj(mask):
        out = 0
        for w in S:
            if (mask >> w) & 1:
                out |= 1 << pos[w]
        return out
    t0 = time.time()
    act, sc = wcover.active_words(geo, rec_in, topk=topk)
    sup = rec_in['supports']
    L = core.gellmann()
    box = [(L[q], -sup[2 * q + 1] - 1e-7, sup[2 * q] + 1e-7) for q in range(8)]
    rc = FG.FastCone(C, box=box, wgeo=geo, wwords=act)
    logf = open(os.path.join(HERE, 'logs', 'robsub_%s.log' % tag), 'w')
    cols = [1 << j for j in range(len(S))]
    best_lb, hist, ncuts, complete = 0.0, [], 0, False
    while time.time() - t0 < secs:
        val, muS = PC.lp_dual(cols, len(S))
        mu = np.zeros(nb)
        for j, w in enumerate(S):
            mu[w] = muS[j]
        best, bestT, U, nodes, exact = FG.price_deadline(C, mu, rc, 10 ** 7, deadline=min(t0 + secs, time.time() + 40))
        lb = float(muS.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'lp': float(val), 'best': float(best), 'U': float(U), 'exact': bool(exact), 'lb': lb, 'best_lb': best_lb,
               'nodes': nodes, 'nwords_Wpp': len(rc.wwords), 'ncuts': ncuts, 't': round(time.time() - t0, 1)}
        hist.append(rec)
        print(json.dumps(rec), file=logf, flush=True)
        if best_lb > T + 0.05:
            break
        if exact and best <= 1 + 1e-7:
            complete = True
            best_lb = max(best_lb, float(val))
            break
        if bestT is None or best <= 1 + 1e-7:
            break
        Gw = rc.solve_G(bestT[1])
        viol = []
        if Gw is not None:
            Gw = (Gw + Gw.conj().T) / 2
            Gw = Gw / np.trace(Gw).real
            for wi in range(nb):
                if wi in rc.wwords:
                    continue
                if not core.word_test(geo, Gw, wi)[0]:
                    mg = core.word_margin(geo, Gw, wi)[0]
                    if mg < -1e-9:
                        viol.append((mg, wi))
        if viol:
            viol.sort()
            rc.wwords = list(rc.wwords) + [wi for _, wi in viol[:20]]
            rc.cache = {}
            ncuts += 1
            continue
        cols = maximal_masks(cols + [proj(FG.closure(rc, nb, bestT[1]))])
    out = {'lib': lib, 'idx': idx, 'T': T, 'subset_size': len(S), 'seed': seed, 'n_active_words_initial': topk,
           'robust_subset_lb_all_W': best_lb,
           'complete': complete, 'settled': bool(best_lb > T + 1e-6), 'iters': len(hist), 'ncuts': ncuts,
           'nwords_Wpp': len(rc.wwords), 'hist_tail': hist[-3:], 'time': round(time.time() - t0, 1)}
    json.dump(out, open(os.path.join(HERE, 'results', 'robsub_%s.json' % tag), 'w'), indent=1)
    print(json.dumps({q: v for q, v in out.items() if q != 'hist_tail'}))


if __name__ == '__main__':
    main()
