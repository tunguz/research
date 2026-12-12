#!/usr/bin/env python3
"""Geometry-free pricing by branch and bound over generators.
Given word weights mu (sum M), find whether some closed word set T whose cone
cone(elig T) meets W_A (a relaxation of W) has mu(T) >= tau.  If not, then
every Bob setting at every admissible marginal excludes weight < tau, so at
least M/tau settings are needed at EVERY state (uniform bound; numerical).
Nodes: K (generators forced in), X (generators excluded); E = all \\ X must
meet W_A; bound = mu(T(K)).  Exact enumeration (every W-meeting set is
dominated by some leaf).  Usage: gf_bb.py mu.npy tau out.json [minutes]"""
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
    hitQ = S.mask_bool[:, Q]                     # ng x |Q|
    fcI = FastCone(S, np.eye(3))
    ALL = (1 << S.ng) - 1
    cache = {}
    meet_list, nomeet_list = [], []
    stats = {'sdp': 0, 'fast': 0, 'nodes': 0, 'leaves': 0}

    def wmeet(E):
        r = cache.get(E)
        if r is not None:
            return r
        for F in nomeet_list:
            if E & ~F == 0:          # E subset of non-meeting F
                cache[E] = False; return False
        for F in meet_list:
            if F & ~E == 0:          # E superset of meeting F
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
        ok = ('Solved' in st)            # AlmostSolved counted as meeting (conservative for the bound)
        cache[E] = ok
        (meet_list if ok else nomeet_list).append(E)
        return ok

    t0 = time.time()
    best = 0.0; bestE = None
    leaves_over = []
    stack = [(0, 0, np.ones(len(Q), dtype=bool))]
    timed_out = False
    while stack:
        K, X, TK = stack.pop()
        b = float(muQ[TK].sum())
        if b < tau - 1e-12:
            continue
        stats['nodes'] += 1
        if time.time() - t0 > minutes * 60:
            timed_out = True
            break
        free = ALL & ~K & ~X
        # cut weight of each free generator
        fl = [g for g in range(S.ng) if (free >> g) & 1]
        if fl:
            cut = (~hitQ[fl][:, TK]) @ muQ[TK]
            j = int(np.argmax(cut))
        if not fl or cut[j] <= 1e-15:
            stats['leaves'] += 1
            if b > best:
                best = b; bestE = ALL & ~X
            leaves_over.append([b, S.gen_list(ALL & ~X)])
            continue
        g = fl[j]
        # include child (pushed first -> explored after exclude)
        stack.append((K | (1 << g), X, TK & hitQ[g]))
        E2 = ALL & ~(X | (1 << g))
        if wmeet(E2):
            stack.append((K, X | (1 << g), TK))
        if stats['nodes'] % 2000 == 0:
            print(json.dumps({'nodes': stats['nodes'], 'stack': len(stack), 'sdp': stats['sdp'], 'fast': stats['fast'], 'best': best,
                              'leaves_over_tau': len(leaves_over), 't': round(time.time() - t0, 1)}), flush=True)
    res = {'tau': tau, 'mu_total': float(mu.sum()), 'support': int(len(Q)), 'complete': not timed_out, 'best_found': best,
           'n_leaves_over_tau': len(leaves_over), 'leaves_over_tau': leaves_over[:50], 'stats': stats,
           'time': round(time.time() - t0, 1),
           'implied_uniform_lower_bound': (float(mu.sum()) / tau) if (not timed_out and not leaves_over) else None}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'leaves_over_tau'}), flush=True)


if __name__ == '__main__':
    main()
