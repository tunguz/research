#!/usr/bin/env python3
"""Numerical sanity check (not part of the exact verification): primal SDP
feasibility of  I = sum_lines l_i v_i v_i^dag + sum_planes B_a Y_a B_a^dag  (l >= 0,
Y_a >= 0) for (i) certified dead words (planes a^perp of the word's rays),
(ii) certified clique pairs (common perpendiculars and shared planes), and
(iii) random word pairs of the same configurations as a positive control (some
should be feasible, i.e. jointly excludable).  Infeasibility is read from the
optimal value of  max t  s.t.  t I <= sum ...,  sum-trace = 3  (t* >= 1 - tol
means I is in the cone).  Uses only numpy + cvxpy (Clarabel)."""
import itertools, json, os, random, sys
import numpy as np
import cvxpy as cp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify as V

rays, bases, keys = V.build_library()
RN = [np.array([V.to_c(t) for t in r]) / np.linalg.norm([V.to_c(t) for t in r]) for r in rays]


def perp(a):
    Qm, _ = np.linalg.qr(np.column_stack([a, np.eye(3)]))
    return Qm[:, 1:3]


def tstar(lines, planes):
    """max t s.t. sum l_i v v^dag + sum B Y B^dag = M, M - t I >= 0, tr M = 3."""
    terms = []
    cons = []
    l = cp.Variable(len(lines), nonneg=True) if lines else None
    M = 0
    if lines:
        M = M + sum(l[i] * np.outer(v, v.conj()) for i, v in enumerate(lines))
    for B in planes:
        Y = cp.Variable((2, 2), hermitian=True)
        cons.append(Y >> 0)
        M = M + B @ Y @ B.conj().T
    t = cp.Variable()
    cons += [M - t * np.eye(3) >> 0, cp.real(cp.trace(M)) == 3]
    p = cp.Problem(cp.Maximize(t), cons)
    p.solve(solver=cp.CLARABEL)
    return float(t.value) if t.value is not None else None, p.status


def pair_sets(R1, R2):
    lines, planes = [], []
    for a in R1:
        for b in R2:
            c = np.cross(a, b)
            if np.linalg.norm(c) < 1e-9:
                planes.append(perp(a))
            else:
                v = c.conj() / np.linalg.norm(c)
                lines.append(v)
    return lines, planes


rng = random.Random(7)
out = {'dead': [], 'clique_pairs': [], 'random_pairs': []}
dead = [json.loads(l) for l in open(os.path.join(V.E2, 'results/dead7_exact.jsonl'))]
for r in rng.sample(dead, 15):
    idx, w = r['idx'], r['certified_word']['word']
    planes = [perp(RN[bases[idx[x]][w[x]]]) for x in range(7)]
    t, st = tstar([], planes)
    out['dead'].append([idx, w, t, st])
cl = []
for fn in ('results/clique7.jsonl', 'results/clique7_retry.jsonl'):
    cl += [json.loads(l) for l in open(os.path.join(V.E2, fn))]
cl = [r for r in cl if r.get('all_pairs_certified') and len(r['clique_numeric']) >= 7]
for r in rng.sample(cl, 6):
    idx = r['idx']
    words = [tuple(w) for w in r['clique_numeric']]
    for w1, w2 in itertools.combinations(words, 2):
        R1 = [RN[bases[idx[x]][w1[x]]] for x in range(7)]
        R2 = [RN[bases[idx[x]][w2[x]]] for x in range(7)]
        t, st = tstar(*pair_sets(R1, R2))
        out['clique_pairs'].append([idx, t, st])
    for _ in range(10):
        w1 = tuple(rng.randrange(3) for _ in range(7)); w2 = tuple(rng.randrange(3) for _ in range(7))
        R1 = [RN[bases[idx[x]][w1[x]]] for x in range(7)]
        R2 = [RN[bases[idx[x]][w2[x]]] for x in range(7)]
        t, st = tstar(*pair_sets(R1, R2))
        out['random_pairs'].append([idx, list(w1), list(w2), t, st])
summ = {
    'dead_max_t': max(x[2] for x in out['dead']),
    'clique_pairs_n': len(out['clique_pairs']),
    'clique_pairs_max_t': max(x[1] for x in out['clique_pairs']),
    'random_pairs_n': len(out['random_pairs']),
    'random_pairs_feasible(t>=0.999)': sum(1 for x in out['random_pairs'] if x[3] is not None and x[3] >= 0.999),
}
out['summary'] = summ
print(json.dumps(summ, indent=1))
json.dump(out, open(os.path.join(HERE, 'sdp_sanity_out.json'), 'w'), indent=1)
