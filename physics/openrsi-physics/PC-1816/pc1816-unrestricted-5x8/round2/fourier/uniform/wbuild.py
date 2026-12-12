#!/usr/bin/env python3
"""Build a symmetric polytope outer approximation W' of W from single-word dual
matrices (numerical stage).  Iterative: support of W in a direction (word
cutting planes) -> its single-word duals H_w -> add all 72 symmetric images ->
compare the polytope support with W's support in random directions; add cuts
where the polytope is loosest.

Writes data/wcuts.json: list of {word, H (hvec, unit Frobenius norm)} and the
support comparison log.  Numerical only.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from geom import Geometry, act_G  # noqa: E402
from oracle import Oracle, hvec, hmat, TW  # noqa: E402
from wshape import support  # noqa: E402


def plane_psd_min(geo, orc, w, H):
    word = geo.words[w]
    mins = []
    for x, o in enumerate(word):
        U = geo.planes_f[3 * x + o]
        mins.append(np.linalg.eigvalsh(U.conj().T @ H @ U).min())
    return min(mins)


def sym_images(geo, syms, w, H):
    out = []
    for s in syms:
        U = s['U']
        Hc = np.conj(H) if s['conj'] else H
        H2 = U @ Hc @ U.conj().T
        out.append((s['word_perm'][w], H2))
    return out


def poly_support(cuts, L):
    """max Tr(L G) s.t. Tr G = 1, Tr(H_i G) >= 0  (LP in hvec(G))."""
    c = -(hvec(L) * TW)
    A = np.array([-(hvec(H) * TW) for _, H in cuts]) if cuts else None
    res = linprog(c, A_ub=A, b_ub=np.zeros(len(cuts)) if cuts else None,
                  A_eq=np.array([[1, 1, 1, 0, 0, 0, 0, 0, 0]]), b_eq=[1.0],
                  bounds=[(None, None)] * 9, method='highs')
    if res.status != 0:
        return np.inf, None
    return -res.fun, hmat(res.x)


def rand_dir(rng):
    x = rng.normal(size=9)
    L = hmat(x)
    L = L - np.trace(L).real / 3 * np.eye(3)
    return L / np.linalg.norm(L)


def main():
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    geo = Geometry()
    orc = Oracle(geo)
    syms = geo.symmetries()
    rng = np.random.default_rng(1)
    S = json.load(open(os.path.join(HERE, 'data', 'wshape_S0.json')))
    cuts = []
    keys = set()
    log = open(os.path.join(HERE, 'logs', 'wbuild.log'), 'w')

    def add_dual(r):
        nadd = 0
        for w, H in r['H'].items():
            nrm = np.linalg.norm(H)
            if nrm < 1e-6:
                continue
            H = H / nrm
            H = (H + H.conj().T) / 2
            if plane_psd_min(geo, orc, w, H) < -1e-7:
                continue
            for w2, H2 in sym_images(geo, syms, w, H):
                key = (w2, tuple(np.round(hvec(H2), 5)))
                if key in keys:
                    continue
                keys.add(key)
                cuts.append((w2, H2))
                nadd += 1
        return nadd

    axes = []
    for k in range(9):
        e = np.zeros(9)
        e[k] = 1
        L = hmat(e)
        L = L - np.trace(L).real / 3 * np.eye(3)
        if np.linalg.norm(L) > 1e-9:
            axes += [L / np.linalg.norm(L), -L / np.linalg.norm(L)]
    t0 = time.time()
    for L in axes:
        r = support(geo, orc, L, S)
        S = r['S']
        n = add_dual(r)
        print(json.dumps({'phase': 'axes', 'W_support': r['value'], 'added': n, 'ncuts': len(cuts),
                          'time': round(time.time() - t0, 1)}), file=log, flush=True)
    for rnd in range(rounds):
        # find loosest direction among random samples
        worst = None
        for _ in range(60):
            L = rand_dir(rng)
            ps, Gp = poly_support(cuts, L)
            # quick lower bound for W support: check whether Gp is in W
            worst_c = (ps, L, Gp)
            if worst is None or ps > worst[0]:
                worst = worst_c
        # compute W support in a few of the sampled directions and record gaps
        gaps = []
        for _ in range(8):
            L = rand_dir(rng)
            ps, Gp = poly_support(cuts, L)
            r = support(geo, orc, L, S)
            S = r['S']
            gaps.append(ps - r['value'])
            add_dual(r)
        print(json.dumps({'phase': 'refine', 'round': rnd, 'max_gap': max(gaps), 'mean_gap': float(np.mean(gaps)),
                          'ncuts': len(cuts), 'nS': len(S), 'time': round(time.time() - t0, 1)}), file=log, flush=True)
        json.dump({'cuts': [{'word': int(w), 'H': [float(v) for v in hvec(H)]} for w, H in cuts], 'S': [int(w) for w in S]},
                  open(os.path.join(HERE, 'data', 'wcuts.json'), 'w'))
        if max(gaps) < 2e-3:
            break


if __name__ == '__main__':
    main()
