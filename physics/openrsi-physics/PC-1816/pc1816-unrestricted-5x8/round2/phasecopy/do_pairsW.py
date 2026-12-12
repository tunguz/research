#!/usr/bin/env python3
"""Any-state lower bounds from W-uniformly incompatible word pairs, with exact
pairW certificates (see cert_gen.py / verify_certs.py).

For a candidate pair (w1, w2) a lazy cutting loop decides numerically whether
C({w1, w2}) meets W: minimise ||G - I/3||_F over G >= 0, tr G = 1,
G in C({w1, w2}) and G excludable for the words S collected so far (CVXPY);
if infeasible, the pair is W-incompatible and S is passed to the exact
certificate SDP; otherwise the optimiser is tested against all words (fast
cone) and violated words are added to S; if none is violated, the optimiser is
a point of W where one setting excludes both words.
The anticlique is grown greedily (candidates: an anticlique at G = I first,
then words with few eligible generators).
Usage: do_pairsW.py SEED A B [--target 7] [--extra 1] [--tag T] [--minutes M]
Writes certs/pairsW_<tag>.json (kind pairW).
"""
import argparse
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import fastcone as FCN  # noqa: E402
import cert_gen as CG  # noqa: E402
import wset  # noqa: E402
from evaluator import Config  # noqa: E402

warnings.filterwarnings('ignore')


def primal_central(C, S, gens):
    import cvxpy as cp
    G, cons = wset.build_W(C, [C.words[w] for w in S])
    lines, common = gens
    expr = 0
    if lines:
        cs = cp.Variable(len(lines), nonneg=True)
        for i, v in enumerate(lines):
            vf = CG.fl_vec(v)
            expr = expr + cs[i] * np.outer(vf, vf.conj())
    for a in common:
        U = CG.U_of(a)
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        expr = expr + U @ X @ U.conj().T
    cons.append(expr == G)
    prob = cp.Problem(cp.Minimize(cp.norm(G - np.eye(3) / 3, 'fro')), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        return 'error', None
    if prob.status in ('optimal', 'optimal_inaccurate'):
        return prob.status, (G.value + G.value.conj().T) / 2
    return prob.status, None


def violated_some(C, G, rng, limit):
    cone = FCN.FastCone(C, 3 * G / np.trace(G).real)
    order = rng.permutation(len(C.words))
    out = []
    for w in order:
        if not FCN.word_planes_feasible(cone, int(w)):
            out.append(int(w))
            if len(out) >= limit:
                break
    return out


def w_test_pair(EC, C, pw, S0, rng, max_rounds=30, add=12):
    gens = EC.pair_generators(*pw)
    S = list(S0)
    for rnd in range(max_rounds):
        st, G = primal_central(C, S, gens)
        if G is None:
            if st in ('infeasible', 'infeasible_inaccurate'):
                return True, S, rnd
            return None, S, rnd
        viol = violated_some(C, G, rng, add)
        if not viol:
            return False, G, rnd
        S += [w for w in viol if w not in set(S)]
    return None, S, max_rounds


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    ap.add_argument('a', type=int)
    ap.add_argument('b', type=int)
    ap.add_argument('--target', type=int, default=7)
    ap.add_argument('--extra', type=int, default=1)
    ap.add_argument('--tag', default=None)
    ap.add_argument('--minutes', type=float, default=20)
    ap.add_argument('--rng', type=int, default=0)
    ap.add_argument('--start', default=None, help='json file with an anticlique at I (certs/pairsI_*.json)')
    args = ap.parse_args()
    t0 = time.time()
    seeds = CM.load_seeds()
    name = 'eis%d_%d:Z6c_%d%d' % (seeds[args.seed]['k'], args.seed, args.a, args.b)
    tag = args.tag or name.replace(':', '_')
    EC = CG.ExactClass(args.seed, (args.a, args.b))
    C = Config(EC.al)
    nb = len(C.words)
    rng = np.random.default_rng(args.rng)
    cone0 = FCN.FastCone(C, None)
    elig = [FCN.word_elig(cone0, w) for w in range(nb)]
    ngen = np.array([bin(e).count('1') for e in elig])
    cand = []
    if args.start and os.path.exists(args.start):
        cand = list(json.load(open(args.start)).get('anticlique', []))
    order = cand + [int(w) for w in np.argsort(ngen + rng.uniform(0, 1, nb)) if int(w) not in set(cand)]
    status = {}
    certs = {}
    chosen = []
    out = {'kind': 'pairW', 'name': name, **CG.class_header(EC)}
    log = open(os.path.join(CM.HERE, 'logs', 'pairsW_%s.log' % tag), 'a')
    for w in order:
        if time.time() - t0 > args.minutes * 60:
            break
        ok = True
        for u in chosen:
            key = (min(u, w), max(u, w))
            if key not in status:
                pw = (C.words[key[0]], C.words[key[1]])
                res, S, rounds = w_test_pair(EC, C, pw, [], rng)
                if res is True:
                    cert, info = CG.certify(EC, [C.words[x] for x in S], pair_words=pw, at_I=False)
                    if cert is None:
                        res = None
                    else:
                        certs[key] = cert
                status[key] = res
                print(json.dumps({'pair': key, 'result': res, 'rounds': rounds, 'S': len(S) if isinstance(S, list) else None,
                                  't': round(time.time() - t0, 1)}), file=log, flush=True)
            if status[key] is not True:
                ok = False
                break
        if ok:
            chosen.append(w)
            print('chosen', len(chosen), 'word', w, '%.0fs' % (time.time() - t0), flush=True)
            if len(chosen) >= 2:
                srt = sorted(chosen)
                out.update({'anticlique': srt, 'words': [list(map(int, C.words[x])) for x in srt],
                            'pairs': [certs[(p, q)] for p, q in itertools.combinations(srt, 2)],
                            'lower_bound_settings': len(srt), 'time': round(time.time() - t0, 1)})
                json.dump(out, open(os.path.join(CM.HERE, 'certs', 'pairsW_%s.json' % tag), 'w'))
            if len(chosen) >= args.target + args.extra:
                break
    out['pairs_tested'] = len(status)
    out['pairs_W_compatible'] = sum(1 for v in status.values() if v is False)
    out['pairs_undecided'] = sum(1 for v in status.values() if v is None)
    out['time'] = round(time.time() - t0, 1)
    if len(chosen) >= 2:
        json.dump(out, open(os.path.join(CM.HERE, 'certs', 'pairsW_%s.json' % tag), 'w'))
    print(json.dumps({k: out.get(k) for k in ('name', 'lower_bound_settings', 'pairs_tested', 'pairs_W_compatible',
                                              'pairs_undecided', 'time')}))


if __name__ == '__main__':
    main()
