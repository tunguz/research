#!/usr/bin/env python3
"""Numerical stress test of the functional tie-break on DIFFERENT tied frames (numerical).

Gap in the track's evidence: in test_triangle.py part B the naive failures always come from two
copies of the SAME frame (reordered), and the functional rule (argmax of f) is order-independent,
so 'tie-break gives 1' would hold for any order-independent rule.  Here the adversary instead uses
DIFFERENT tied frames that contain antipodal transverse vectors:
  * A and its negation N(A) = {(v1, -v2, -v3)}  (resolves the same diagonal D, transverse set -U_A);
  * A and diagonal-phase rotations (v1, e^{it} v2, e^{ip} v3);
  * general tied frames from an LP: random unit u_k in C^2 and weights w_k > 0 with
      sum w = s1, sum w u = 0, sum w u u^dag = diag(s2, s3)       (s1 = s2 + s3),
    vectors sqrt(w_k) e^{i phi_k} (1, u_k);
  * the frames of track part B (+- pair type).
For each collection: a random real functional f on C^2 = R^4 nonzero on all transverse vectors;
check (1) every tied frame has a positive-f vector (mean-zero lemma), (2) EVERY pair of
positive-f vectors (any frames, incl. the same frame) is non-orthogonal, with the quantitative
floor  |<v,v'>|/(|v||v'|) = |1 + u^dag u'|/2 >= |u+u'|^2/4 >= (f(u)+f(u'))^2 / (4 |f|^2),
(3) the naive order-dependent rule fails on the adversarial ordering.
Writes results/stress.json.
"""
import json
import os
import sys

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(HERE, 'copied_src'))
import frames as F            # noqa: E402
import test_triangle as TT    # noqa: E402


def lp_tied_frame(s, K, rng):
    """General tied frame (not +- pair type) or None if LP infeasible with margin."""
    Z = rng.normal(size=(K, 2)) + 1j * rng.normal(size=(K, 2))
    U = Z / np.linalg.norm(Z, axis=1, keepdims=True)
    A_eq = np.stack([np.ones(K), U[:, 0].real, U[:, 0].imag, U[:, 1].real, U[:, 1].imag,
                     np.abs(U[:, 0]) ** 2, (U[:, 0] * U[:, 1].conj()).real,
                     (U[:, 0] * U[:, 1].conj()).imag], axis=0)
    b_eq = np.array([s[0], 0, 0, 0, 0, s[1], 0, 0])
    A_eq = np.hstack([A_eq, np.zeros((8, 1))])
    A_ub = np.hstack([-np.eye(K), np.ones((K, 1))])        # t - w_k <= 0
    c = np.zeros(K + 1)
    c[-1] = -1.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(K), A_eq=A_eq, b_eq=b_eq,
                  bounds=[(0, None)] * K + [(0, 1)], method='highs')
    if res.status != 0 or res.x[-1] < 1e-4:
        return None
    w = res.x[:K]
    ph = np.exp(2j * np.pi * rng.random(K))
    V = (np.sqrt(w) * ph)[:, None] * np.hstack([np.ones((K, 1)), U])
    assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-9)
    return V


def negate(V):
    W = V.copy()
    W[:, 1:] *= -1
    return W


def phase_rot(V, t, p):
    W = V.copy()
    W[:, 1] *= np.exp(1j * t)
    W[:, 2] *= np.exp(1j * p)
    return W


def transverse(V):
    return V[:, 1:] / V[:, :1]


def fval(f, T):
    return T.real @ f[:2] + T.imag @ f[2:]


def main():
    rng = np.random.default_rng(20261206)
    stats = dict(collections=0, lp_frames=0, lp_failures=0, frames_total=0,
                 positive_pairs_checked=0, min_normalized_inner=np.inf,
                 floor_violations=0, naive_failures=0, min_margin_ratio=np.inf)
    for it in range(400):
        s2 = rng.random()
        s3 = s2 * rng.random()
        if it % 8 == 0:
            s3 = s2
        s = np.array([s2 + s3, s2, s3])
        coll = []
        # base frames: one LP frame and one +- pair frame
        V = None
        for _ in range(20):
            V = lp_tied_frame(s, int(rng.integers(9, 16)), rng)
            if V is not None:
                break
            stats['lp_failures'] += 1
        if V is not None:
            stats['lp_frames'] += 1
            coll += [V, negate(V), phase_rot(V, np.pi, 0.0), phase_rot(V, 0.0, np.pi),
                     phase_rot(V, rng.random() * 2 * np.pi, rng.random() * 2 * np.pi)]
        W = TT.tied_frame(s, int(rng.integers(2, 6)), rng)
        coll += [W, negate(W), W[::-1]]
        # drop numerically-zero vectors
        coll = [X[np.linalg.norm(X, axis=1) > 1e-12] for X in coll]
        Ts = [transverse(X) for X in coll]
        allT = np.concatenate(Ts)
        for _ in range(1000):
            f = rng.normal(size=4)
            if np.min(np.abs(fval(f, allT))) > 1e-6:
                break
        else:
            raise RuntimeError('no functional')
        fn = np.linalg.norm(f)
        # (1) mean-zero lemma -> positive vector in every frame
        for X, T in zip(coll, Ts):
            wts = np.abs(X[:, 0]) ** 2
            assert np.linalg.norm(wts @ T) < 1e-8 * max(1.0, wts.sum())
            assert fval(f, T).max() > 0
        # (2) every pair of positive-f vectors (all frames, incl. same frame) non-orthogonal
        P = []
        for X, T in zip(coll, Ts):
            fv = fval(f, T)
            for k in np.nonzero(fv > 0)[0]:
                P.append((X[k] / np.linalg.norm(X[k]), T[k], fv[k]))
        for i in range(len(P)):
            for j in range(i + 1, len(P)):
                vi, ui, fi = P[i]
                vj, uj, fj = P[j]
                ip = abs(np.vdot(vi, vj))
                floor = (fi + fj) ** 2 / (4 * fn ** 2)
                stats['positive_pairs_checked'] += 1
                stats['min_normalized_inner'] = min(stats['min_normalized_inner'], ip)
                stats['min_margin_ratio'] = min(stats['min_margin_ratio'], ip / floor)
                if ip < floor * (1 - 1e-9) - 1e-15:
                    stats['floor_violations'] += 1
        # (3) naive order-dependent rule on the adversarial pair (frame, negated frame):
        #     put the vector with the largest |transverse real part| first in X, and its
        #     antipode first in N(X).
        X = coll[-3]
        k = int(np.argmax(np.abs(transverse(X)[:, 0])))
        order = np.r_[k, np.delete(np.arange(X.shape[0]), k)]
        X1, X2 = X[order], negate(X)[order]
        nv = F.naive_tied_selection([X1, X2])
        if F.all_inner_min([X1, X2], nv) < 1e-12:
            stats['naive_failures'] += 1
        stats['frames_total'] += len(coll)
        stats['collections'] += 1
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    with open(os.path.join(HERE, 'results', 'stress.json'), 'w') as fh:
        json.dump(stats, fh, indent=1, default=float)
    print(stats)
    assert stats['floor_violations'] == 0


if __name__ == '__main__':
    main()
