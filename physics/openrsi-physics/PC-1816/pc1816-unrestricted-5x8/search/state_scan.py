#!/usr/bin/env python3
"""Non-maximally-entangled scan for a given Alice configuration.

1. List strong triples of special lines (exclusion >= threshold).
2. For every pair, find a common positive-definite metric H (= G^{-1}).
3. Cluster the H's; for each, compute the minimum number of projective Bob
   settings with HConfig (exhaustive over projective Bob for that state).
Reports the best (smallest) cover over all candidate states, H = I included.
"""
import argparse
import itertools
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from h_evaluator import HConfig, strong_triples, common_H
from cover import milp_min_cover, lp_cover_bound, popcount


def find_common_H(S, T, tol=1e-8, verbose=False):
    """Vectorised: for each triple t1 write H = sum_i d_i u_i u_i^* (u_i dual
    basis of t1) and solve the 6 real linear conditions making t2 H-orthogonal.
    Keep H with d > 0 (positive definite) and a unique solution."""
    from evaluator import perp
    Sarr = np.array(S)
    trip = np.array([t for t, m in T])
    Hs = []
    keys = set()
    for a_idx, (t1, m1) in enumerate(T):
        i, j, k = t1
        U = np.array([perp(S[j], S[k]), perp(S[i], S[k]), perp(S[i], S[j])])   # (3,3)
        rest = trip[a_idx + 1:]
        if len(rest) == 0:
            break
        V = Sarr[rest]                                   # (n,3,3): three vectors per triple
        # proj[n, a, i] = <u_i, v_a>
        proj = np.einsum('id,nad->nai', U.conj(), V)
        pairs = [(0, 1), (0, 2), (1, 2)]
        # condition sum_i d_i conj(<u_i,v_a>) <u_i,v_b> = 0
        Cm = np.stack([proj[:, a, :].conj() * proj[:, b, :] for a, b in pairs], axis=1)   # (n,3,3)
        R = np.concatenate([Cm.real, Cm.imag], axis=1)  # (n,6,3)
        _, sv, vh = np.linalg.svd(R)
        d = vh[:, -1, :]                                 # (n,3)
        ok = (sv[:, -1] < tol) & (sv[:, -2] > 1e-6)
        pos = np.all(d > 1e-9, axis=1) | np.all(d < -1e-9, axis=1)
        for q in np.nonzero(ok & pos)[0]:
            dd = np.abs(d[q])
            Hm = sum(dd[r] * np.outer(U[r], U[r].conj()) for r in range(3))
            Hm = Hm / np.trace(Hm).real * 3
            key = tuple(np.round(np.concatenate([Hm.real.ravel(), Hm.imag.ravel()]), 5))
            if key not in keys:
                keys.add(key); Hs.append(Hm)
        if verbose and a_idx % 500 == 0:
            print('  triple', a_idx, '/', len(T), 'distinct H so far', len(Hs), flush=True)
    return Hs


def scan(alice, threshold=20, max_pairs=None, verbose=True):
    C0 = HConfig(alice, np.eye(3))
    S, T = strong_triples(C0, threshold)
    if verbose:
        print('special lines', len(S), 'strong triples', len(T), flush=True)
    Hs = find_common_H(S, T, verbose=verbose)
    npairs = len(T) * (len(T) - 1) // 2
    if not any(np.linalg.norm(np.eye(3) - K) < 1e-6 for K in Hs):
        Hs.insert(0, np.eye(3))
    if verbose:
        print('pairs', npairs, 'distinct candidate states', len(Hs), flush=True)
    results = []
    for Hm in Hs:
        C = HConfig(alice, Hm)
        ms = C.candidate_masks()
        lp = lp_cover_bound(list(ms), len(C.words))
        k = None
        if lp <= 9.5:
            k, _ = milp_min_cover(list(ms), len(C.words))
        ev = np.linalg.eigvalsh(np.linalg.inv(Hm))
        results.append({'k': k, 'lp': lp, 'G_eigs': (ev / ev.sum()).tolist(),
                        'H': [[(complex(z).real, complex(z).imag) for z in row] for row in Hm]})
    results.sort(key=lambda r: (r['lp'], r['k'] if r['k'] else 99))
    return results


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cabello', action='store_true')
    ap.add_argument('--lib'); ap.add_argument('--idx')
    ap.add_argument('--threshold', type=int, default=20)
    args = ap.parse_args()
    if args.cabello:
        w = np.exp(2j * np.pi / 3)
        F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]
        def flip(v, k):
            v = v.copy(); v[k] = -v[k]; return v
        alice = [list(np.eye(3)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    else:
        import library_sweep as LS
        LS.init(args.lib)
        idx = [int(t) for t in args.idx.split(',')]
        alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    t = time.time()
    res = scan(alice, args.threshold)
    for r in res[:8]:
        print('k', r['k'], 'lp %.3f' % r['lp'], 'G spectrum', np.round(r['G_eigs'], 4))
    print('%.0fs' % (time.time() - t))


if __name__ == '__main__':
    main()
