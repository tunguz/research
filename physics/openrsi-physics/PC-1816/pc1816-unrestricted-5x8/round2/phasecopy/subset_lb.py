#!/usr/bin/env python3
"""Lower bounds on the number of Bob POVM settings at a fixed marginal G from
word SUBSETS: for any subset S of Alice words, the fractional cover number of
S (over all Bob POVMs at G) is a lower bound for the full cover number, since
any cover of all words covers S.  For each S we run exact column generation
restricted to S (best-first branch and bound pricing of cg_farley over the
words of S only, on the conservative cone cgz.SlackCone: a set counts as
infeasible only if G is at Frobenius distance > eps from its cone).  If the
pricing budget is exhausted, the Farley bound mu(S)/max(1, U) is used instead.

S is chosen iteratively: round 0 random; later rounds take the words with the
largest dual weights of the restricted master LP over ALL words built from
every column found so far (closures over all words), plus random words.
Numerical (Clarabel SOCP, HiGHS LP).
Usage: subset_lb.py SEED A B [--G g.json] [--K 80] [--rounds 8] [--budget 20000]
        [--minutes 20] [--tag T]
Writes data/sub_<tag>.json (checkpointed per round).
"""
import argparse
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import fastcone as FCN  # noqa: E402
import cgz  # noqa: E402
from evaluator import Config  # noqa: E402
from cover import maximal_masks, popcount  # noqa: E402
import povm_check as PC  # noqa: E402
import cg_farley as CF  # noqa: E402
import run_eval as RE  # noqa: E402


def cg_on_subset(C, cone, S, budget, max_iter=400, t_limit=None):
    """Exact CG restricted to word subset S (list of word indices).
    Returns (value_or_None, best_valid_lb, columns_over_all_words, complete)."""
    nb = len(C.words)
    pos = {w: i for i, w in enumerate(S)}
    k = len(S)

    def restrict(mask):
        out = 0
        for w, i in pos.items():
            if (mask >> w) & 1:
                out |= 1 << i
        return out

    cols_full = []
    cols = [1 << i for i in range(k)]
    best_lb = 0.0
    t0 = time.time()
    for it in range(max_iter):
        val, mu_s = PC.lp_dual(cols, k)
        mu = np.zeros(nb)
        mu[np.array(S)] = mu_s
        best, bestT, U, nodes, exact = CF.price_best_first(C, mu, cone, budget)
        lb = float(mu.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        if exact and best <= 1 + 1e-7:
            return float(val), max(best_lb, float(val)), cols_full, True, it
        if bestT is None or best <= 1 + 1e-7:
            return None, best_lb, cols_full, False, it
        c = RE.closure_of(cone, nb, bestT[1])
        cols_full.append(c)
        cols = maximal_masks(cols + [restrict(c)])
        if t_limit and time.time() - t0 > t_limit:
            return None, best_lb, cols_full, False, it
    return None, best_lb, cols_full, False, max_iter


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    ap.add_argument('a', type=int)
    ap.add_argument('b', type=int)
    ap.add_argument('--G')
    ap.add_argument('--K', type=int, default=80)
    ap.add_argument('--rounds', type=int, default=8)
    ap.add_argument('--budget', type=int, default=20000)
    ap.add_argument('--minutes', type=float, default=20)
    ap.add_argument('--eps', type=float, default=1e-7)
    ap.add_argument('--rng', type=int, default=0)
    ap.add_argument('--tag', default=None)
    ap.add_argument('--stop-above', type=float, default=1e9)
    args = ap.parse_args()
    seeds = CM.load_seeds()
    al = CM.distinct_bases(CM.z6c_config(CM.seed_matrix(seeds[args.seed]), args.a, args.b))
    G = cgz.load_G(args.G)
    C = Config(al)
    nb = len(C.words)
    cone = cgz.SlackCone(C, G, args.eps)
    rng = np.random.default_rng(args.rng)
    name = 'eis%d_%d:Z6c_%d%d' % (seeds[args.seed]['k'], args.seed, args.a, args.b)
    tag = args.tag or name.replace(':', '_') + ('' if G is None else '_G')
    outp = os.path.join(CM.HERE, 'data', 'sub_%s.json' % tag)
    logp = os.path.join(CM.HERE, 'logs', 'sub_%s.log' % tag)
    log = open(logp, 'a')
    bad = FCN.unexcludable_words(C, cone)
    res = {'name': name, 'G_file': args.G, 'G': None if G is None else [[[float(z.real), float(z.imag)] for z in row] for row in G],
           'm': C.m, 'words': nb, 'K': args.K, 'eps': args.eps, 'budget': args.budget, 'unexcludable': len(bad), 'rounds': []}
    if bad:
        res['verdict'] = 'some word not excludable at this G (no game at this G)'
        json.dump(res, open(outp, 'w'), indent=1)
        print(json.dumps(res))
        return
    all_cols = list(C.candidate_masks(include_free=False)) if G is None else []
    best = {'lb': 0.0}
    t0 = time.time()
    S = sorted(rng.choice(nb, args.K, replace=False).tolist())
    for r in range(args.rounds):
        val, lb, newcols, complete, iters = cg_on_subset(C, cone, S, args.budget,
                                                         t_limit=max(30, args.minutes * 60 - (time.time() - t0)))
        all_cols = maximal_masks(all_cols + newcols)
        rec = {'round': r, 'S': S, 'value': val, 'lb': lb, 'complete': complete, 'iters': iters,
               'ncols_all': len(all_cols), 'time': round(time.time() - t0, 1), 'sdps': len(cone.cache),
               'unknown_status': cone.n_unknown}
        res['rounds'].append(rec)
        if lb > best['lb']:
            best = {'lb': lb, 'round': r, 'S': S, 'complete': complete}
        res['best'] = best
        print(json.dumps({k: v for k, v in rec.items() if k != 'S'}), file=log, flush=True)
        json.dump(res, open(outp, 'w'))
        if best['lb'] > args.stop_above or time.time() - t0 > args.minutes * 60:
            break
        # next subset: top dual weights of the restricted master over all words
        cols = maximal_masks(all_cols + [1 << i for i in range(nb)])
        _, mu = PC.lp_dual(cols, nb)
        order = [int(w) for w in np.argsort(-mu)]
        top = [w for w in order if mu[w] > 1e-9][: (2 * args.K) // 3]
        restw = [w for w in range(nb) if w not in set(top)]
        extra = rng.choice(restw, args.K - len(top), replace=False).tolist()
        S = sorted(set(top) | set(int(x) for x in extra))
    res['all_cols'] = [hex(x) for x in all_cols]
    json.dump(res, open(outp, 'w'))
    print(json.dumps({'name': name, 'best_lb': best['lb'], 'complete': best.get('complete'), 'rounds': len(res['rounds']),
                      'time': round(time.time() - t0, 1)}))


if __name__ == '__main__':
    main()
