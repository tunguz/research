#!/usr/bin/env python3
"""Extent of W (marginals G >= 0, tr G = 1, at which every Alice word is
excludable) for one Z6c class, by cutting planes: optimise a linear (or
lambda_min) objective over the words collected so far (CVXPY/Clarabel), check
all words at the optimiser with the fast cone, add violated words, repeat.
Directions: lambda_min, and +-tr(L_k G) for the 8 Gell-Mann matrices L_k.
Outputs the cut-word set (an outer description of W that is exact at every
reported optimiser), the support values and the optimisers (sample points of
W).  Numerical.
Usage: wext.py SEED A B [--tag T]   -> data/wext_<tag>.json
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
from evaluator import Config  # noqa: E402
import wset  # noqa: E402


def gellmann():
    L = []
    for i in range(3):
        for j in range(i + 1, 3):
            M = np.zeros((3, 3), dtype=complex); M[i, j] = M[j, i] = 1; L.append(M)
            M = np.zeros((3, 3), dtype=complex); M[i, j] = -1j; M[j, i] = 1j; L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return L


def solve_on(C, words, objective):
    import cvxpy as cp
    G, cons = wset.build_W(C, [C.words[w] for w in words])
    if isinstance(objective, str):
        t = cp.Variable()
        prob = cp.Problem(cp.Maximize(t), cons + [G - t * np.eye(3) >> 0])
    else:
        prob = cp.Problem(cp.Maximize(cp.real(cp.trace(objective @ G))), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception as e:
        return 'error ' + repr(e), None, None
    if prob.status not in ('optimal', 'optimal_inaccurate'):
        return prob.status, None, None
    Gv = (G.value + G.value.conj().T) / 2
    return prob.status, Gv, float(prob.value)


def violated(C, G):
    cone = FCN.FastCone(C, 3 * G / np.trace(G).real)
    return [w for w in range(len(C.words)) if not FCN.word_planes_feasible(cone, w)]


def cut_loop(C, S, objective, rng, max_rounds=60, add=60):
    for rnd in range(max_rounds):
        st, G, val = solve_on(C, S, objective)
        if G is None:
            return {'status': st, 'empty': st in ('infeasible', 'infeasible_inaccurate')}, S
        v = violated(C, G)
        if not v:
            return {'status': st, 'value': val, 'G': G, 'rounds': rnd + 1}, S
        new = [w for w in v if w not in set(S)]
        if not new:
            return {'status': 'stalled', 'value': val, 'G': G, 'rounds': rnd + 1, 'violated_in_set': len(v)}, S
        if len(new) > add:
            new = [int(x) for x in rng.choice(new, add, replace=False)]
        S = S + new
    return {'status': 'round cap', 'value': val, 'G': G}, S


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    ap.add_argument('a', type=int)
    ap.add_argument('b', type=int)
    ap.add_argument('--tag', default=None)
    args = ap.parse_args()
    seeds = CM.load_seeds()
    al = CM.distinct_bases(CM.z6c_config(CM.seed_matrix(seeds[args.seed]), args.a, args.b))
    C = Config(al)
    name = 'eis%d_%d:Z6c_%d%d' % (seeds[args.seed]['k'], args.seed, args.a, args.b)
    tag = args.tag or name.replace(':', '_')
    rng = np.random.default_rng(0)
    t0 = time.time()
    S = violated(C, np.eye(3) / 3)
    if not S:
        # start from a few random words
        S = [int(x) for x in rng.choice(len(C.words), 30, replace=False)]
    out = {'name': name, 'm': C.m, 'dirs': []}
    r, S = cut_loop(C, S, 'lmin', rng)
    out['lmin'] = {k: (v.tolist() if isinstance(v, np.ndarray) else v) for k, v in r.items() if k != 'G'}
    pts = []
    if r.get('G') is None:
        out['W'] = 'empty' if r.get('empty') else 'undecided: ' + str(r.get('status'))
    else:
        G = r['G']
        out['lmin']['eig'] = np.linalg.eigvalsh(G).tolist()
        out['lmin']['tmax'] = float(np.linalg.eigvalsh(G)[0])
        pts.append(G)
        L = gellmann()
        for k, D in enumerate(L):
            for sgn in (1, -1):
                r2, S = cut_loop(C, S, sgn * D, rng)
                rec = {'k': k, 'sign': sgn, 'status': r2.get('status')}
                if r2.get('G') is not None:
                    rec['value'] = r2['value']
                    rec['eig'] = np.linalg.eigvalsh(r2['G']).tolist()
                    pts.append(r2['G'])
                out['dirs'].append(rec)
        # value at I/3 for comparison: tr(L_k I/3) = 0 -> W = {I/3} iff all support values ~ 0
        sup = [d.get('value', 0.0) for d in out['dirs']]
        out['max_support'] = float(max(sup)) if sup else None
        out['W'] = 'nonempty'
        out['W_is_singleton_I3'] = bool(max(abs(x) for x in sup) < 1e-4) if sup else None
    out['cut_words'] = [int(w) for w in S]
    out['points'] = [[[[float(z.real), float(z.imag)] for z in row] for row in P] for P in pts]
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(CM.HERE, 'data', 'wext_%s.json' % tag), 'w'))
    print(json.dumps({k: v for k, v in out.items() if k not in ('cut_words', 'points', 'dirs')}))


if __name__ == '__main__':
    main()
