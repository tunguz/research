#!/usr/bin/env python3
"""Numerical (primal SDP) consistency check, a different method from the
exact dual certificates.

For a word set T, "one Bob setting excludes every word of T at G" is tested
directly in the primal: G = sum_s V_s Y_s V_s^dag, Y_s PSD, where s runs over
the subspaces {a_1,...,a_|T|}^perp (one ray a_i from each word of T), with
orthonormal bases V_s from scipy.linalg.null_space (no cross products).  We
minimize ||G - sum_s V_s Y_s V_s^dag||_F (Clarabel via cvxpy); distance ~ 0
means feasible.

Per class and test point G:
  * all 3^7 single words: excludable at G?  (is G numerically in W?)
  * the clique pairs of the pairW certificate: jointly excludable at G?
    (must NOT be, if G is in W, by the exact certificate)
  * positive control: 60 random word pairs, how many are jointly excludable.
Test points: the 'lmin' point of each class's pointsG file (exact rational G
from the track, used here only as a test point), plus G = I/3 for class 152.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import itertools
import json
import random
import sys
import time
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def setup(tag):
    import indep_check as ic
    fn = {'c152': 'pairsW_c152.json', 'c157': 'pairsW_c157.json', 'c098': 'pairsW_c098.json'}[tag]
    cert = json.load(open(os.path.join(ic.CERTDIR, fn)))
    cols = [[ic.Q(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
    bases = ic.build_config(cols, tuple(cert['gen']))
    R = [[np.array([t.c() for t in u]) / np.linalg.norm([t.c() for t in u]) for u in B] for B in bases]
    pts = json.load(open(os.path.join(ic.CERTDIR, 'pointsG_%s.json' % tag)))['points']
    P = [p for p in pts if p['label'] == 'lmin'][0]
    G = np.array([[ic.parse(z).c() for z in row] for row in P['G']])
    return cert, R, G


def excl_distance(R, T, G):
    import cvxpy as cp
    from scipy.linalg import null_space
    subs = {}
    # enumerate one ray per word: rays of word i are R[x][w_i[x]], x = 0..6
    rays_per_word = [[R[x][w[x]] for x in range(len(w))] for w in T]
    for combo in itertools.product(*[range(len(r)) for r in rays_per_word]):
        M = np.vstack([rays_per_word[i][combo[i]].conj() for i in range(len(T))])
        V = null_space(M, rcond=1e-9)
        if V.shape[1] == 0:
            continue
        P = V @ V.conj().T
        key = tuple(np.round(np.concatenate([P.real.flatten(), P.imag.flatten()]), 8))
        subs[key] = V
    S = 0
    cons = []
    for V in subs.values():
        k = V.shape[1]
        if k == 1:
            y = cp.Variable(nonneg=True)
            S = S + y * np.outer(V[:, 0], V[:, 0].conj())
        else:
            Y = cp.Variable((k, k), hermitian=True)
            cons.append(Y >> 0)
            S = S + V @ Y @ V.conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(G - S, 'fro')), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
    return float(prob.value), len(subs)


def task(args):
    tag, which = args
    t0 = time.time()
    cert, R, G = setup(tag)
    if which == 'I':
        G = np.eye(3) / 3
    out = {'tag': tag, 'point': which, 'G_eigs': sorted(np.linalg.eigvalsh(G).tolist())}
    # all single words
    dists = []
    for w in itertools.product(range(3), repeat=7):
        d, _ = excl_distance(R, [w], G)
        dists.append(d)
    dists = np.array(dists)
    out['n_words'] = len(dists)
    out['word_dist_max'] = float(dists.max())
    out['n_words_dist_gt_1e-6'] = int((dists > 1e-6).sum())
    out['n_words_dist_gt_1e-4'] = int((dists > 1e-4).sum())
    # clique pairs
    words = [tuple(w) for w in cert['words']]
    pd = []
    for u, v in itertools.combinations(words, 2):
        d, ns = excl_distance(R, [u, v], G)
        pd.append(d)
    out['clique_size'] = len(words)
    out['clique_pair_dist_min'] = float(min(pd))
    out['clique_pair_dist_max'] = float(max(pd))
    out['n_clique_pairs_jointly_excludable(dist<1e-6)'] = int(sum(1 for d in pd if d < 1e-6))
    # positive control
    rng = random.Random(7 + len(tag))
    allw = list(itertools.product(range(3), repeat=7))
    rd = []
    for _ in range(60):
        u, v = rng.sample(allw, 2)
        d, _ = excl_distance(R, [u, v], G)
        rd.append(d)
    out['random_pairs_jointly_excludable(dist<1e-6)'] = int(sum(1 for d in rd if d < 1e-6))
    out['random_pairs_total'] = len(rd)
    # neighbour control: pairs differing in one position from a clique word
    nd = []
    for w in words[:4]:
        for x in range(7):
            w2 = list(w); w2[x] = (w2[x] + 1) % 3
            d, _ = excl_distance(R, [w, tuple(w2)], G)
            nd.append(d)
    out['neighbour_pairs_jointly_excludable(dist<1e-6)'] = int(sum(1 for d in nd if d < 1e-6))
    out['neighbour_pairs_total'] = len(nd)
    out['seconds'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'numcons_%s_%s.json' % (tag, which)), 'w'), indent=1)
    print(json.dumps(out), flush=True)
    return out


if __name__ == '__main__':
    import multiprocessing as mp
    jobs = [('c152', 'I'), ('c152', 'lmin'), ('c157', 'lmin'), ('c098', 'lmin')]
    ctx = mp.get_context('spawn')
    with ctx.Pool(2) as pool:
        res = pool.map(task, jobs, chunksize=1)
    json.dump(res, open(os.path.join(HERE, 'numerical_consistency.json'), 'w'), indent=1)
    print('done')
