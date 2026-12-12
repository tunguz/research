#!/usr/bin/env python3
"""Independent generous re-run of track N's robust word-subset bound for
e57 [1,4,11,12,16,17] (W diagonal, I/3 not in W): same 40-word subset
(random.Random(1).sample), robust column generation over W'' = padded
Gell-Mann box + exact constraints of active words + lazy exact word cuts,
but every cone test is the GENEROUS distance test of stress_lib.GenCone
(accept if dist(cone(E), W'') <= eps).  The witness of each heavy column is
checked against ALL words of W.  Also: subset covers at a grid of points of
W (fixed G).  Output: robsub_generous.json in this folder."""
import json
import os
import random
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
from cover import maximal_masks  # noqa: E402


def main():
    lib, idx, k, seed = 'e57', [1, 4, 11, 12, 16, 17], 40, 1
    eps = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-6
    rec_in = None
    for l in open(os.path.join(SL.ANY, 'results', 'classify.jsonl')):
        r = json.loads(l)
        if r['lib'] == lib and r['idx'] == idx:
            rec_in = r
    al = core.alice_from(lib, idx)
    geo = core.Geo(al)
    C = PC.Config(al)
    nb = len(C.words)
    S = sorted(random.Random(seed).sample(range(nb), k))
    pos = {w: j for j, w in enumerate(S)}

    def proj(mask):
        o = 0
        for w in S:
            if (mask >> w) & 1:
                o |= 1 << pos[w]
        return o
    sup = rec_in['supports']
    L = core.gellmann()
    box = [(L[q], -sup[2 * q + 1] - 1e-7, sup[2 * q] + 1e-7) for q in range(8)]
    out = {'lib': lib, 'idx': idx, 'subset': S, 'eps': eps, 'supports': sup}
    # active words: those with largest duals in the lambda_min SOCP (any valid word set is fine)
    r0 = core.solve_W(geo, objective='lmin')
    nrm = np.linalg.norm(r0['word_duals'], axis=1)
    act = [int(i) for i in np.argsort(-nrm)[:6]]
    rc = SL.GenCone(C, box=box, wgeo=geo, wwords=act, eps=eps)
    cols = [1 << j for j in range(len(S))]
    t0 = time.time()
    hist = []
    best_lb, complete = 0.0, False
    while time.time() - t0 < 900:
        val, muS = PC.lp_dual(cols, len(S))
        mu = np.zeros(nb)
        for j, w in enumerate(S):
            mu[w] = muS[j]
        best, bestT, U, nodes, exact = SL.price(C, mu, rc, deadline=time.time() + 120)
        lb = float(muS.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        hist.append({'lp': float(val), 'best': float(best), 'U': float(U), 'exact': exact, 'lb': lb,
                     'nwords': len(rc.wwords), 't': round(time.time() - t0, 1)})
        print(json.dumps(hist[-1]), flush=True)
        if exact and best <= 1 + 1e-7:
            complete = True
            best_lb = max(best_lb, float(val))
            break
        if bestT is None:
            break
        idxE = [g for g in range(len(rc.masks)) if (bestT[1] >> g) & 1]
        d, Gw = rc._solve([g for g in idxE if g < rc.nl], [g - rc.nl for g in idxE if g >= rc.nl], want_G=True)
        Gw = (Gw + Gw.conj().T) / 2
        Gw = Gw / np.trace(Gw).real
        viol = []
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
            rc.dist = {}
            continue
        cols = maximal_masks(cols + [proj(FG.closure(rc, nb, bestT[1]))])
    out['robust_generous'] = {'best_lb': best_lb, 'complete': complete, 'final_lp': hist[-1]['lp'] if hist else None,
                              'iters': len(hist), 'hist_tail': hist[-4:], 'nwords_Wpp': len(rc.wwords),
                              'status_count': rc.status_count, 'time': round(time.time() - t0, 1)}
    json.dump(out, open(os.path.join(HERE, 'robsub_generous.json'), 'w'), indent=1)
    print(json.dumps(out['robust_generous']), flush=True)


if __name__ == '__main__':
    main()
