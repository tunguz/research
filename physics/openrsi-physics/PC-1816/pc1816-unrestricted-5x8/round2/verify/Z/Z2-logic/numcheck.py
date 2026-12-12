#!/usr/bin/env python3
"""Numerical semantic cross-check (skeptic Z2) of the pairW certificates.

Independent SDP model of the exclusion cones (steered convention, rays a):
  K(w)      = sum_{a in w} PSD(a^perp)
  K(w1, w2) = sum_{a in w1, b in w2} PSD(a^perp cap b^perp)
At sample marginals G we compute dist(G, K) = min ||G - X||_F over X in K
(Clarabel).  The exact certificates imply: whenever all helper words w_j of a
pair certificate are excludable at G (dist ~ 0), the pair is NOT jointly
excludable (dist > 0).  A violation would expose a semantic error in the
exact checkers.  Also reports how often non-anticlique pairs ARE jointly
excludable (non-degeneracy of the test).
Points: the track's exact points (certs/pointsG_cXXX.json, claimed in W),
G = I/3, and random marginals near I/3.
"""
import os
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import json
import sys
import time
import itertools
from fractions import Fraction as Fr

import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify as IV  # noqa: E402  (own code: exact config rebuild)

PC = IV.PC


def cfloat(B):
    return [np.array([t.c() for t in u]) for u in B]


def perp_plane(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    U = np.array([vh[1].conj(), vh[2].conj()]).T
    assert np.allclose(a.conj() @ U, 0, atol=1e-12)
    return U


def gens_word(F, w):
    return [perp_plane(F[x][o]) for x, o in enumerate(w)], []


def gens_pair(F, w1, w2):
    planes, lines = [], []
    for x1, o1 in enumerate(w1):
        a = F[x1][o1]
        for x2, o2 in enumerate(w2):
            b = F[x2][o2]
            v = np.cross(a.conj(), b.conj())
            if np.linalg.norm(v) < 1e-10 * np.linalg.norm(a) * np.linalg.norm(b):
                planes.append(perp_plane(a))
            else:
                v = v / np.linalg.norm(v)
                lines.append(v)
    return planes, lines


def dist(G, planes, lines):
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    c = cp.Variable(len(lines), nonneg=True) if lines else None
    expr = 0
    for X, U in zip(Xs, planes):
        expr = expr + U @ X @ U.conj().T
    if lines:
        expr = expr + sum(c[k] * np.outer(v, v.conj()) for k, v in enumerate(lines))
    t = cp.Variable()
    cons = [X >> 0 for X in Xs] + [cp.norm(cp.vec(expr - G, order='F'), 2) <= t]
    prob = cp.Problem(cp.Minimize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    return float(t.value) if prob.status in ('optimal', 'optimal_inaccurate') else float('nan')


def run_class(cl, n_random=6, max_points=None, n_other_pairs=40, seed=1):
    cert = json.load(open(IV.CERTS[cl]))
    bases, _ = IV.build_config(cert['seed_columns_Zomega'], cert['gen'])
    F = [cfloat(B) for B in bases]
    pts_file = PC + '/round2/phasecopy/certs/pointsG_c%03d.json' % cl
    pts = json.load(open(pts_file))['points']
    Gs = []
    for P in pts:
        G = np.array([[IV.parse(z).c() for z in row] for row in P['G']])
        Gs.append(('pt:%s' % P.get('label'), G))
    if max_points:
        Gs = Gs[:max_points]
    Gs.append(('I/3', np.eye(3) / 3))
    rng = np.random.default_rng(seed)
    for k in range(n_random):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        Hh = (A + A.conj().T) / 2
        G = np.eye(3) / 3 + 0.04 * Hh / np.linalg.norm(Hh, 2)
        G = G / np.trace(G).real
        Gs.append(('rand%d' % k, G))
    words = [tuple(w) for w in cert['words']]
    pairs = {frozenset([tuple(c['pair'][0]), tuple(c['pair'][1])]): c for c in cert['pairs']}
    helpers = sorted({tuple(w) for c in cert['pairs'] for w in c['words']} | set(words))
    # other pairs for non-degeneracy: random pairs of helper/anticlique words not in the anticlique set
    allw = list(itertools.product(range(3), repeat=len(bases)))
    other = []
    while len(other) < n_other_pairs:
        i, j = rng.choice(len(allw), 2, replace=False)
        other.append((allw[i], allw[j]))
    out = {'class': cl, 'points': []}
    tol = 1e-6
    viol = 0
    for lab, G in Gs:
        t0 = time.time()
        dw = {w: dist(G, *gens_word(F, w)) for w in helpers}
        dp = {}
        for u, v in itertools.combinations(words, 2):
            dp[(u, v)] = dist(G, *gens_pair(F, u, v))
        do = [dist(G, *gens_pair(F, u, v)) for u, v in other]
        rec = {'label': lab, 'eig': sorted(np.linalg.eigvalsh(G).tolist()),
               'max_dist_anticlique_words': max(dw[w] for w in words),
               'n_helpers': len(helpers), 'n_helpers_excludable': sum(dw[w] < tol for w in helpers),
               'min_dist_anticlique_pairs': min(dp.values()),
               'n_other_pairs_jointly_excludable': sum(d < tol for d in do), 'n_other_pairs': len(do)}
        # consistency with the exact implication
        for (u, v), d in dp.items():
            c = pairs[frozenset([u, v])]
            hs = [tuple(w) for w in c['words']]
            if all(dw[w] < tol for w in hs) and d < tol:
                viol += 1
                rec.setdefault('violations', []).append([u, v, d])
        rec['n_pairs_with_all_helpers_excludable'] = sum(
            all(dw[tuple(w)] < tol for w in pairs[frozenset([u, v])]['words']) for (u, v) in dp)
        rec['time'] = time.time() - t0
        out['points'].append(rec)
        print('c%03d %-10s eig %s  maxdist(words)=%.2e  helpers excl %d/%d  pairs w/ all helpers %d/%d  '
              'min dist(anticlique pairs)=%.3e  other pairs feasible %d/%d  viol=%d  %.1fs' % (
                  cl, lab, np.round(rec['eig'], 4), rec['max_dist_anticlique_words'],
                  rec['n_helpers_excludable'], len(helpers), rec['n_pairs_with_all_helpers_excludable'], len(dp),
                  rec['min_dist_anticlique_pairs'], rec['n_other_pairs_jointly_excludable'], len(do),
                  len(rec.get('violations', [])), rec['time']), flush=True)
    out['violations_total'] = viol
    return out


if __name__ == '__main__':
    cls = [int(x) for x in sys.argv[1].split(',')]
    maxp = int(sys.argv[2]) if len(sys.argv) > 2 else None
    res = {}
    for cl in cls:
        res[str(cl)] = run_class(cl, max_points=maxp)
        json.dump(res, open(os.path.join(HERE, 'numcheck_%s.json' % sys.argv[1].replace(',', '_')), 'w'),
                  indent=1, default=str)
    print('total violations', sum(r['violations_total'] for r in res.values()))
