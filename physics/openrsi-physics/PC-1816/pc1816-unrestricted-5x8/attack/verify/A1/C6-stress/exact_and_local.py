#!/usr/bin/env python3
"""(a) EXACT (sympy) check that the balanced pair attains the floor 2 s1/trD - 1 symbolically.
(b) Local adversary AROUND the floor-attaining pair: perturb both frames (exactly resolving D),
    then Nelder-Mead to push the construction's selected Alice/Bob pair toward orthogonality.
    Every evaluation is also checked against the per-instance lemma bound
    sqrt(cA cB) - sqrt((1-cA)(1-cB)) (stronger than the floor).
(c) Positive control: the real-analogue 5x11 pseudo-telepathy game (followup JSON) at the
    maximally entangled state -- the construction must NOT apply (some input has max c < 1/2),
    and no deterministic strategy has positive Born probability on all pairs (checked by
    brute force over Alice words x per-Bob-input feasibility).
Writes results/exact_and_local.json.
"""
import itertools
import json
import os
import time
import numpy as np
import sympy as sp
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))


def part_exact():
    s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
    r = s2 + s3
    a2 = sp.sqrt(s1 * s2 / r)
    a3 = sp.sqrt(s1 * s3 / r)
    h = 1 / sp.sqrt(2)
    V = [sp.Matrix([a2, sp.sqrt(s2), 0]) * h, sp.Matrix([a2, -sp.sqrt(s2), 0]) * h,
         sp.Matrix([a3, 0, sp.sqrt(s3)]) * h, sp.Matrix([a3, 0, -sp.sqrt(s3)]) * h]
    G = sp.zeros(3, 3)
    for v in V:
        G += v * v.T
    gram_ok = sp.simplify(G - sp.diag(s1, s2, s3)) == sp.zeros(3, 3)
    cs = [sp.simplify(v[0] ** 2 / (v.T * v)[0]) for v in V]
    c_ok = all(sp.simplify(c - s1 / (s1 + s2 + s3)) == 0 for c in cs)
    x, y = V[0], V[1]
    inner = sp.simplify((x.T * y)[0] / sp.sqrt((x.T * x)[0] * (y.T * y)[0]))
    floor = 2 * s1 / (s1 + s2 + s3) - 1
    attain_ok = sp.simplify(inner - floor) == 0
    # the same with x,y normalized to unit and lemma equality
    # rational instance s = (3,1,1): floor 1/5
    sub = {s1: 3, s2: 1, s3: 1}
    inst = dict(gram=str(G.subs(sub)), inner=str(sp.nsimplify(inner.subs(sub))),
                floor=str(sp.nsimplify(floor.subs(sub))))
    return dict(symbolic_gram_equals_D=bool(gram_ok), all_overlaps_equal_cstar=bool(c_ok),
                symbolic_inner_minus_floor_is_zero=bool(attain_ok), inner_symbolic=str(inner),
                note='inner product of the +/- pair is real and positive iff s1 > s2+s3; '
                     'at s1 = s2+s3 the pair is orthogonal (floor 0, tie-break needed)',
                rational_instance_311=inst)


def frame_from_X(Q0, X, s):
    Qp = Q0 + X
    U, _, Vh = np.linalg.svd(Qp, full_matrices=False)
    Q = U @ Vh
    return Q.conj() * np.sqrt(s)[None, :]


def cvals(V):
    return np.abs(V[:, 0]) ** 2 / np.sum(np.abs(V) ** 2, axis=1)


def local_adversary(rng, s, n_starts=40):
    s = np.asarray(s, float)
    trD = s.sum()
    cstar = s[0] / trD
    floor = 2 * cstar - 1
    r = s[1] + s[2]
    a2, a3 = np.sqrt(s[0] * s[1] / r), np.sqrt(s[0] * s[2] / r)
    VA0 = np.array([[a2, np.sqrt(s[1]), 0], [a2, -np.sqrt(s[1]), 0],
                    [a3, 0, np.sqrt(s[2])], [a3, 0, -np.sqrt(s[2])]], dtype=complex) / np.sqrt(2)
    VB0 = VA0[[1, 0, 2, 3]]
    assert np.allclose(VA0.T @ VA0.conj(), np.diag(s))
    QA0 = (VA0 / np.sqrt(s)[None, :]).conj()
    QB0 = (VB0 / np.sqrt(s)[None, :]).conj()
    K = 4
    lemma_viol = 0
    nevals = [0]

    def obj(z):
        nonlocal lemma_viol
        XA = (z[:3 * K] + 1j * z[3 * K:6 * K]).reshape(K, 3)
        XB = (z[6 * K:9 * K] + 1j * z[9 * K:]).reshape(K, 3)
        VA = frame_from_X(QA0, XA, s)
        VB = frame_from_X(QB0, XB, s)
        ca, cb = cvals(VA), cvals(VB)
        ka, kb = int(np.argmax(ca)), int(np.argmax(cb))
        x = VA[ka] / np.linalg.norm(VA[ka])
        y = VB[kb] / np.linalg.norm(VB[kb])
        val = abs(np.vdot(x, y))
        lem = np.sqrt(ca[ka] * cb[kb]) - np.sqrt((1 - ca[ka]) * (1 - cb[kb]))
        if val < lem - 1e-12:
            lemma_viol += 1
        nevals[0] += 1
        return val

    best = np.inf
    best_pert = np.inf
    for st in range(n_starts):
        eps = 10 ** rng.uniform(-8, -2)
        z0 = eps * rng.normal(size=12 * K)
        v0 = obj(z0)
        best_pert = min(best_pert, v0)
        o = minimize(obj, z0, method='Nelder-Mead',
                     options=dict(maxiter=3000, maxfev=6000, xatol=1e-13, fatol=1e-15,
                                  initial_simplex=None))
        best = min(best, o.fun)
    return dict(s=list(s), floor=floor, best_after_random_perturbation=best_pert,
                best_after_NM=best, best_over_floor=best / floor,
                below_floor=bool(best < floor - 1e-12), lemma_violations=lemma_viol,
                evaluations=nevals[0], starts=n_starts)


def load_game(path):
    d = json.load(open(path))

    def val(e):
        if isinstance(e, list):   # element of Q(sqrt3) given as [a, b] -> a + b sqrt3 (not expected)
            return e[0] + e[1] * np.sqrt(3)
        return float(e)

    def meas(m):
        out = []
        for eff in m:
            w = eff['weight']
            wv = w[0] / w[1] if isinstance(w, list) else float(w)
            v = np.array([val(e) for e in eff['vector']], dtype=float)
            out.append(wv * np.outer(v, v))
        return out
    A = [meas(m) for m in d['alice']]
    B = [meas(m) for m in d['bob']]
    return d, A, B


def part_positive_control():
    path = os.path.join(HERE, '..', '..', '..', '..', 'followup', 'real-analogue-game.json')
    path = os.path.normpath(path)
    d, A, B = load_game(path)
    for P in A + B:
        assert np.allclose(sum(P), np.eye(3), atol=1e-12)
    s = np.ones(3) / np.sqrt(3)
    psi = np.zeros(9); psi[[0, 4, 8]] = s

    def born(EA, EB):
        return float(psi @ np.kron(EA, EB) @ psi)
    # construction hypothesis: max normalized overlap with e1 of rank-one filtered vectors
    maxc = []
    for P in A + B:
        cs = []
        for E in P:
            w, V = np.linalg.eigh(E)
            for k in range(3):
                if w[k] > 1e-12:
                    v = np.sqrt(s) * V[:, k]
                    cs.append(abs(v[0]) ** 2 / np.sum(np.abs(v) ** 2))
        maxc.append(max(cs))
    # brute force: every Alice word, does some Bob input have no outcome with p>0 on all x?
    nA = [len(P) for P in A]
    words_ok = 0
    for word in itertools.product(*[range(n) for n in nA]):
        alive = True
        for Q in B:
            if not any(all(born(A[x][word[x]], Qb) > 1e-12 for x in range(len(A))) for Qb in Q):
                alive = False
                break
        if alive:
            words_ok += 1
    return dict(game=path, shape=[len(A), len(B)], max_c_per_input=maxc,
                construction_applicable=bool(min(maxc) > 0.5),
                classical_perfect_words=words_ok, n_words=int(np.prod(nA)),
                note='state maximally entangled: s1 = s2 = s3 so s1 < s2+s3; the construction must fail '
                     'and the game must have no perfect deterministic strategy')


def main():
    t0 = time.time()
    rng = np.random.default_rng(31)
    out = {}
    path = os.path.join(HERE, 'results', 'exact_and_local.json')
    out['exact_balanced_pair'] = part_exact()
    print('exact', out['exact_balanced_pair'], flush=True)
    json.dump(out, open(path, 'w'), indent=1, default=float)
    out['positive_control_real_analogue'] = part_positive_control()
    print('posctrl', out['positive_control_real_analogue'], flush=True)
    json.dump(out, open(path, 'w'), indent=1, default=float)
    out['local_adversary'] = []
    for s in ([1.2, 0.6, 0.4], [3.0, 1.0, 1.0], [1.001, 0.5, 0.5], [2.0, 0.9, 0.1], [1.00001, 0.7, 0.3001 - 0.0001]):
        rec = local_adversary(rng, s)
        print('local', rec, flush=True)
        out['local_adversary'].append(rec)
        json.dump(out, open(path, 'w'), indent=1, default=float)
    out['seconds'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
