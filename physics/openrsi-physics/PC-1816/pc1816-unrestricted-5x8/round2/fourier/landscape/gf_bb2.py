#!/usr/bin/env python3
"""Geometry-free pricing B&B over generators, with forced-inclusion propagation.
Same semantics as gf_bb.py: decide whether some closed word set T with
cone(elig T) meeting W_A has mu(T) >= tau.  At each node every free generator
g that cuts the current T(K) is tested: if all\\(X+g) does not meet W_A, g is
forced into K for the whole subtree (E only shrinks below).  Usage:
gf_bb2.py mu.npy tau out.json [minutes]"""
import json, sys, time
import numpy as np
from fl_common import *


def main():
    mu = np.load(sys.argv[1]); tau = float(sys.argv[2]); out = sys.argv[3]
    minutes = float(sys.argv[4]) if len(sys.argv) > 4 else 60
    S = Setup()
    A = json.load(open('w_map.jsonl.active.json'))
    Q = np.nonzero(mu > 1e-12)[0]
    muQ = mu[Q]
    hitQ = S.mask_bool[:, Q]
    fcI = FastCone(S, np.eye(3))
    ALL = (1 << S.ng) - 1
    cache = {}
    meet_list, nomeet_list = [], []
    stats = {'sdp': 0, 'fast': 0, 'nodes': 0, 'leaves': 0, 'forced': 0}

    def wmeet(E):
        r = cache.get(E)
        if r is not None:
            return r
        for F in nomeet_list:
            if E & ~F == 0:
                cache[E] = False; return False
        for F in meet_list:
            if F & ~E == 0:
                cache[E] = True; return True
        if fcI.feasible(E):
            stats['fast'] += 1
            cache[E] = True; meet_list.append(E); return True
        gl = S.gen_list(E)
        span = [S.lines[g] for g in gl if g < S.nl] + [v for g in gl if g >= S.nl for v in S.planes[g - S.nl].T]
        if not span or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            cache[E] = False; nomeet_list.append(E); return False
        P = GProblem(S); P.add_cone(E)
        for w in A: P.add_word(w)
        st, G, obj, sol = P.solve(D=None, max_iter=400)
        stats['sdp'] += 1
        ok = ('Solved' in st)
        cache[E] = ok
        (meet_list if ok else nomeet_list).append(E)
        return ok

    t0 = time.time()
    best = 0.0
    leaves_over = []
    stack = [(0, 0)]
    timed_out = False
    while stack:
        K, X = stack.pop()
        E = ALL & ~X
        # propagate forced inclusions
        TK = np.ones(len(Q), dtype=bool)
        for g in S.gen_list(K):
            TK &= hitQ[g]
        b = float(muQ[TK].sum())
        if b < tau - 1e-12:
            continue
        changed = True
        while changed and b >= tau - 1e-12:
            changed = False
            free = E & ~K
            for g in S.gen_list(free):
                if not (~hitQ[g] & TK).any():
                    continue            # g does not cut T(K): never exclude it
                if not wmeet(E & ~(1 << g)):
                    K |= 1 << g; TK &= hitQ[g]; stats['forced'] += 1
                    b = float(muQ[TK].sum()); changed = True
                    if b < tau - 1e-12:
                        break
        if b < tau - 1e-12:
            continue
        stats['nodes'] += 1
        if time.time() - t0 > minutes * 60:
            timed_out = True
            break
        free = E & ~K
        fl = [g for g in S.gen_list(free)]
        cut = (~hitQ[fl][:, TK]) @ muQ[TK] if fl else np.zeros(0)
        if not fl or cut.max() <= 1e-15:
            stats['leaves'] += 1
            best = max(best, b)
            leaves_over.append([b, S.gen_list(E)])
            continue
        g = fl[int(np.argmax(cut))]
        stack.append((K | (1 << g), X))          # include
        stack.append((K, X | (1 << g)))          # exclude (E\g meets W_A, checked in propagation)
        if stats['nodes'] % 500 == 0:
            print(json.dumps({'nodes': stats['nodes'], 'stack': len(stack), 'sdp': stats['sdp'], 'fast': stats['fast'],
                              'forced': stats['forced'], 'best': best, 'leaves_over_tau': len(leaves_over),
                              't': round(time.time() - t0, 1)}), flush=True)
    res = {'tau': tau, 'mu_total': float(mu.sum()), 'support': int(len(Q)), 'complete': not timed_out, 'best_found': best,
           'n_leaves_over_tau': len(leaves_over), 'leaves_over_tau': leaves_over[:200], 'stats': stats,
           'time': round(time.time() - t0, 1),
           'implied_uniform_lower_bound': (float(mu.sum()) / tau) if (not timed_out and not leaves_over) else None}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'leaves_over_tau'}), flush=True)


if __name__ == '__main__':
    main()
