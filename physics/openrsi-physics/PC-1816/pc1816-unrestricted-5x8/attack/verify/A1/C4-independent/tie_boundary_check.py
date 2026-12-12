#!/usr/bin/env python3
"""Supplementary NUMERICAL check of the one boundary statement in C4 that depends on (i)
being strict: at Schmidt amplitudes proportional to (2,1,1) (s1 = 2 s2 = 2 s3 = s2 + s3)
the lemma does not apply (g1 = 4 g2 exactly, not >), while (i) claims exclusion via the
tie-break.  Here we re-implement the tie-break selection from the proof (own code) and test
it on random and deliberately tied frames resolving D = diag(2,1,1).

Frames: vectors v_k in C^3 with sum_k v_k v_k^dag = D (a filtered rank-one POVM; every such
frame is a filtered POVM since alpha_k = conj(D^{-1/2} v_k) sums to I).
Selection: if some v has c = |v_1|^2/|v|^2 > 1/2, take the max-c vector; otherwise (tied frame)
take a vector whose transverse part u = (v_2, v_3)/v_1 has f(u) = Re(w^dag u) > 0 for one common
random w.  Success = every pair of selected vectors (any two inputs) has nonzero inner product.
A naive rule (random vector in tied frames) is run as a negative control.
"""
import json
import os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
D = np.array([2.0, 1.0, 1.0])


def haar_u2(rng):
    Z = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))


def generic_frame(rng):
    n = int(rng.integers(3, 9))
    Z = rng.normal(size=(n, 3)) + 1j * rng.normal(size=(n, 3))
    V, _ = np.linalg.qr(Z)                      # n x 3, orthonormal columns
    return V * np.sqrt(D)[None, :]              # rows: filtered vectors


def tied_frame(rng, pool=None):
    kind = int(rng.integers(0, 3))
    # draw the rotation from a small shared pool so that different inputs share transverse
    # directions (this is what makes antipodal u's, i.e. the dangerous case, actually occur)
    W = pool[int(rng.integers(len(pool)))] if pool is not None else haar_u2(rng)
    if kind == 0:     # +-W e1, +-W e2, weights 1/2
        us = [W[:, 0], -W[:, 0], W[:, 1], -W[:, 1]]
        ws = [0.5] * 4
    elif kind == 1:   # three real unit vectors at 120 deg, rotated, weights 2/3
        th = 0.0 if pool is not None else rng.uniform(0, 2 * np.pi)
        us = [W @ np.array([np.cos(th + 2 * np.pi * j / 3), np.sin(th + 2 * np.pi * j / 3)]) for j in range(3)]
        ws = [2.0 / 3] * 3
    else:             # convex mixture of a kind-0 and a kind-1 frame
        t = rng.uniform(0.1, 0.9)
        W2 = pool[int(rng.integers(len(pool)))] if pool is not None else haar_u2(rng)
        th = 0.0 if pool is not None else rng.uniform(0, 2 * np.pi)
        us = [W[:, 0], -W[:, 0], W[:, 1], -W[:, 1]] + \
             [W2 @ np.array([np.cos(th + 2 * np.pi * j / 3), np.sin(th + 2 * np.pi * j / 3)]) for j in range(3)]
        ws = [0.5 * t] * 4 + [2.0 / 3 * (1 - t)] * 3
    rows = []
    for u, w in zip(us, ws):
        ph = np.exp(1j * rng.uniform(0, 2 * np.pi))     # arbitrary global phase per vector
        rows.append(ph * np.sqrt(w) * np.concatenate([[1.0], u]))
    F = np.array(rows)
    assert np.allclose(F.T @ F.conj(), np.diag(D), atol=1e-12), 'frame does not resolve D'
    return F


def select(F, w, rng, naive=False):
    norms2 = np.sum(np.abs(F) ** 2, axis=1)
    c = np.abs(F[:, 0]) ** 2 / norms2
    if c.max() > 0.5 + 1e-9:
        return F[int(np.argmax(c))], 'strict'
    assert np.all(np.abs(c - 0.5) < 1e-9), 'neither strict nor tied'
    if naive:
        return F[int(rng.integers(len(F)))], 'tied'
    u = F[:, 1:] / F[:, [0]]
    f = np.real(u @ np.conj(w))
    assert np.all(np.abs(f) > 1e-9)
    k = int(np.argmax(f))   # any index with f > 0 is allowed; take the largest
    assert f[k] > 0
    return F[k], 'tied'


def run(trials=20000, m=13, seed=20261206):
    rng = np.random.default_rng(seed)
    out = {'trials': trials, 'm': m, 'seed': seed, 'D': D.tolist()}
    fails = 0
    naive_fails = 0
    min_overlap = 1.0
    n_tied = 0
    max_c_generic_min = 1.0
    for _ in range(trials):
        frames = []
        pool = [haar_u2(rng) for _ in range(2)]
        for _ in range(m):
            if rng.random() < 0.6:
                F = tied_frame(rng, pool)
            else:
                F = generic_frame(rng)
                cg = np.abs(F[:, 0]) ** 2 / np.sum(np.abs(F) ** 2, axis=1)
                max_c_generic_min = min(max_c_generic_min, float(cg.max()))
            frames.append(F)
        w = rng.normal(size=2) + 1j * rng.normal(size=2)
        sel = [select(F, w, rng) for F in frames]
        n_tied += sum(1 for _, k in sel if k == 'tied')
        vs = [v / np.linalg.norm(v) for v, _ in sel]
        G = np.abs(np.array(vs).conj() @ np.array(vs).T)
        mo = G[np.triu_indices(m, 1)].min()
        min_overlap = min(min_overlap, float(mo))
        if mo < 1e-9:
            fails += 1
        seln = [select(F, w, rng, naive=True) for F in frames]
        vn = [v / np.linalg.norm(v) for v, _ in seln]
        Gn = np.abs(np.array(vn).conj() @ np.array(vn).T)
        if Gn[np.triu_indices(m, 1)].min() < 1e-9:
            naive_fails += 1
    out.update(tie_break_failures=fails, min_pairwise_overlap=min_overlap,
               tied_selections=n_tied, naive_rule_failures=naive_fails,
               min_over_generic_frames_of_max_c=max_c_generic_min)
    return out


if __name__ == '__main__':
    res = run()
    # lemma predicate at (2,1,1): g = (4,1,1): 4 > 4*1 is False -> lemma does not exclude
    res['lemma_excludes_(2,1,1)'] = bool(4 > 4 * 1)
    res['(i)_condition_s1_ge_s2_plus_s3_at_(2,1,1)'] = bool(2 >= 1 + 1)
    print(json.dumps(res, indent=1))
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(res, open(os.path.join(HERE, 'results', 'tie_boundary_check.json'), 'w'), indent=1)
