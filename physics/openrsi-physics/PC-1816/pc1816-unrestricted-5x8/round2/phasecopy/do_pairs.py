#!/usr/bin/env python3
"""Pairwise-incompatible word sets with EXACT pair certificates.

mode I : anticlique at G = I (clique_lb greedy, conservative cone), then an
         exact pairI certificate for every pair  ->  at G = I every perfect
         game needs >= r Bob settings (r = anticlique size).
mode W : sample points of W (wext_<tag>.json optimisers, and I/3 if every
         word is excludable there); greedy anticlique of words incompatible at
         every sample point; then an exact pairW certificate for every pair,
         using word matrices H_j for the cut words of W (more words are added
         by a cutting loop when the SDP is infeasible)  ->  for EVERY shared
         state, every perfect game needs >= r Bob settings.
Pairs that cannot be certified are dropped (the anticlique is re-greedied
on the certified compatibility information).
Usage: do_pairs.py SEED A B --mode I|W [--target 7] [--tag T] [--minutes M]
Writes certs/pairs<mode>_<tag>.json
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
import cgz  # noqa: E402
import cert_gen as CG  # noqa: E402
import wset  # noqa: E402
from evaluator import Config  # noqa: E402

warnings.filterwarnings('ignore')


def primal_point(EC, C, S, pair):
    """G in W_S (words S) and in C(pair)?  Returns G or None (CVXPY)."""
    import cvxpy as cp
    G, cons = wset.build_W(C, [C.words[w] for w in S])
    lines, common = pair
    expr = 0
    cs = cp.Variable(len(lines), nonneg=True) if lines else None
    for i, v in enumerate(lines):
        vf = CG.fl_vec(v)
        expr = expr + cs[i] * np.outer(vf, vf.conj())
    for a in common:
        U = CG.U_of(a)
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        expr = expr + U @ X @ U.conj().T
    cons.append(expr == G)
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        return None
    if prob.status in ('optimal', 'optimal_inaccurate'):
        return (G.value + G.value.conj().T) / 2
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    ap.add_argument('a', type=int)
    ap.add_argument('b', type=int)
    ap.add_argument('--mode', default='I')
    ap.add_argument('--target', type=int, default=7)
    ap.add_argument('--extra', type=int, default=2, help='aim for target+extra words')
    ap.add_argument('--tag', default=None)
    ap.add_argument('--wext', default=None)
    ap.add_argument('--minutes', type=float, default=30)
    ap.add_argument('--tries', type=int, default=400)
    ap.add_argument('--rng', type=int, default=0)
    ap.add_argument('--maxS', type=int, default=400)
    args = ap.parse_args()
    t0 = time.time()
    seeds = CM.load_seeds()
    name = 'eis%d_%d:Z6c_%d%d' % (seeds[args.seed]['k'], args.seed, args.a, args.b)
    tag = args.tag or name.replace(':', '_')
    EC = CG.ExactClass(args.seed, (args.a, args.b))
    C = Config(EC.al)
    nb = len(C.words)
    if args.mode == 'I':
        points = [np.eye(3, dtype=complex)]
        S_W = []
    else:
        wx = json.load(open(args.wext or os.path.join(CM.HERE, 'data', 'wext_%s.json' % tag)))
        points = [np.array([[complex(*z) for z in row] for row in P]) for P in wx['points']]
        S_W = list(wx['cut_words'])
        cI = FCN.FastCone(C, None)
        if all(FCN.word_planes_feasible(cI, w) for w in range(nb)):
            points.append(np.eye(3, dtype=complex) / 3)
    cones = [cgz.SlackCone(C, 3 * P / np.trace(P).real, 1e-7) for P in points]
    elig = [FCN.word_elig(cones[0], w) for w in range(nb)]
    cache = {}

    def incompatible(w1, w2):
        key = (min(w1, w2), max(w1, w2))
        if key not in cache:
            E = elig[w1] & elig[w2]
            cache[key] = all(not cn.feasible(E) for cn in cones) if E else True
        return cache[key]

    certified = {}      # pair -> cert or False
    rng = np.random.default_rng(args.rng)
    ngen = np.array([bin(e).count('1') for e in elig])
    out = {'name': name, 'mode': args.mode, 'n_points': len(points), **CG.class_header(EC)}
    best_cert = None
    S_extra = []
    for t in range(args.tries):
        key = ngen + rng.uniform(0, 1 + 3 * (t / max(1, args.tries)) * ngen.std(), nb)
        order = np.argsort(key)
        chosen = []
        for w in order:
            w = int(w)
            if all(incompatible(w, u) and certified.get((min(w, u), max(w, u)), True) is not False for u in chosen):
                chosen.append(w)
                if len(chosen) >= args.target + args.extra:
                    break
        if len(chosen) < args.target:
            continue
        # certify all pairs of chosen
        ok_all = True
        for u, w in itertools.combinations(sorted(chosen), 2):
            if (u, w) in certified:
                if certified[(u, w)] is False:
                    ok_all = False
                    break
                continue
            pw = (C.words[u], C.words[w])
            if args.mode == 'I':
                cert, info = CG.certify(EC, [], pair_words=pw, at_I=True)
            else:
                S = list(S_W) + S_extra
                cert = None
                for rnd in range(6):
                    cert, info = CG.certify(EC, [C.words[x] for x in S], pair_words=pw, at_I=False)
                    if cert is not None:
                        break
                    G = primal_point(EC, C, S, EC.pair_generators(*pw))
                    if G is None:
                        break           # SDP infeasible but rounding failed etc.
                    cn = FCN.FastCone(C, 3 * G / np.trace(G).real)
                    viol = [x for x in range(nb) if not FCN.word_planes_feasible(cn, x)]
                    new = [x for x in viol if x not in set(S)]
                    if not new:
                        break           # pair compatible at a point of W
                    new = new[:60]
                    S_extra += new
                    S += new
                    if len(S) > args.maxS:
                        break
            certified[(u, w)] = cert if cert is not None else False
            if cert is None:
                ok_all = False
                print('pair', u, w, 'not certified', info, flush=True)
                break
        if ok_all:
            if best_cert is None or len(chosen) > len(best_cert['anticlique']):
                best_cert = {'anticlique': sorted(chosen),
                             'words': [list(map(int, C.words[w])) for w in sorted(chosen)],
                             'pairs': [certified[(u, w)] for u, w in itertools.combinations(sorted(chosen), 2)]}
                print('certified anticlique of size', len(chosen), '%.0fs' % (time.time() - t0), flush=True)
                out.update(best_cert)
                out['lower_bound_settings'] = len(chosen)
                json.dump(out, open(os.path.join(CM.HERE, 'certs', 'pairs%s_%s.json' % (args.mode, tag)), 'w'))
            if len(chosen) >= args.target + args.extra:
                break
        if time.time() - t0 > args.minutes * 60:
            break
    out['time'] = round(time.time() - t0, 1)
    out['pairs_tested'] = len(certified)
    out['pairs_failed'] = sum(1 for v in certified.values() if v is False)
    if best_cert is None:
        out['lower_bound_settings'] = None
    json.dump(out, open(os.path.join(CM.HERE, 'certs', 'pairs%s_%s.json' % (args.mode, tag)), 'w'))
    print(json.dumps({k: out[k] for k in ('name', 'mode', 'lower_bound_settings', 'pairs_tested', 'pairs_failed', 'time')}))


if __name__ == '__main__':
    main()
