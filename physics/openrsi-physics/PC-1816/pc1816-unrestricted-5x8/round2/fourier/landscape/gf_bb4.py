#!/usr/bin/env python3
"""Geometry-free pricing B&B over generators with ORBITAL BRANCHING and
forced-inclusion propagation.  Decides whether some closed word set T with
cone(elig T) meeting W_A has mu(T) >= tau, for a weighting mu invariant under
the 72-element symmetry group (W_A is group-invariant: its words are closed
under the group).
Node (K, X, H): K forced in, X excluded, H = subgroup fixing K and X setwise.
Branch on g (largest cut): left K+g (H_g = stabiliser of g in H); right
X + H-orbit(g) (valid by symmetry: any solution using some orbit element is
equivalent under H to one using g).  Forced: if E \\ {g} misses W_A, then g
and its H-orbit are forced in.  Usage: gf_bb3.py mu.npy tau out.json [minutes]"""
import json, sys, time
import numpy as np
from fl_common import *


def main():
    mu = np.load(sys.argv[1]); tau = float(sys.argv[2]); out = sys.argv[3]
    minutes = float(sys.argv[4]) if len(sys.argv) > 4 else 60
    S = Setup(); sym = S.symmetries()
    for s in sym:
        assert np.allclose(mu[s['word_perm']], mu), 'mu not invariant'
    A = json.load(open('w_map.jsonl.active.json'))
    assert all(int(s['word_perm'][w]) in set(A) for s in sym for w in A), 'W_A words not closed under the group'
    gp = [s['gen_perm'] for s in sym]
    AB = []
    seenB = set()
    for w in A:
        if w in seenB: continue
        o = sorted(set(int(s['word_perm'][w]) for s in sym)); seenB |= set(o)
        if len(o) <= 18: AB += o
    Q = np.nonzero(mu > 1e-12)[0]
    muQ = mu[Q]
    hitQ = S.mask_bool[:, Q]
    fcI = FastCone(S, np.eye(3))
    ALL = (1 << S.ng) - 1
    cache = {}
    meet_list, nomeet_list = [], []
    stats = {'sdp': 0, 'fast': 0, 'nodes': 0, 'leaves': 0, 'forced': 0, 'pruned_bound': 0}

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
        # stage 1: cheaper relaxation W_B (36 words, a subset of A) -- infeasible => misses W
        P = GProblem(S); P.add_cone(E)
        for w in AB: P.add_word(w)
        st, G, obj, sol = P.solve(D=None, max_iter=400)
        stats['sdpB'] = stats.get('sdpB', 0) + 1
        if 'Infeasible' in st and 'Almost' not in st:
            ok = False
        else:
            P = GProblem(S); P.add_cone(E)
            for w in A: P.add_word(w)
            st, G, obj, sol = P.solve(D=None, max_iter=400)
            stats['sdp'] += 1
            ok = ('Solved' in st)
        cache[E] = ok
        (meet_list if ok else nomeet_list).append(E)
        return ok

    def orbit(g, H):
        return set(gp[h][g] for h in H)

    t0 = time.time()
    best = 0.0
    leaves_over = []
    stack = [(0, 0, tuple(range(len(sym))))]
    timed_out = False
    while stack:
        K, X, H = stack.pop()
        E = ALL & ~X
        TK = np.ones(len(Q), dtype=bool)
        for g in S.gen_list(K):
            TK &= hitQ[g]
        b = float(muQ[TK].sum())
        if b < tau - 1e-12:
            stats['pruned_bound'] += 1
            continue
        changed = True
        while changed and b >= tau - 1e-12:
            changed = False
            for g in S.gen_list(E & ~K):
                if not (~hitQ[g] & TK).any():
                    continue
                if not wmeet(E & ~(1 << g)):
                    for g2 in orbit(g, H):          # H fixes E, so the whole orbit is forced
                        if not (K >> g2) & 1:
                            K |= 1 << g2; TK &= hitQ[g2]; stats['forced'] += 1
                    b = float(muQ[TK].sum()); changed = True
                    if b < tau - 1e-12:
                        break
        if b < tau - 1e-12:
            stats['pruned_bound'] += 1
            continue
        # H must fix the new K too: K grew by H-orbits, so it still does
        stats['nodes'] += 1
        if time.time() - t0 > minutes * 60:
            timed_out = True
            break
        fl = S.gen_list(E & ~K)
        cut = (~hitQ[fl][:, TK]) @ muQ[TK] if fl else np.zeros(0)
        if not fl or cut.max() <= 1e-15:
            stats['leaves'] += 1
            best = max(best, b)
            leaves_over.append([b, S.gen_list(E)])
            continue
        g = fl[int(np.argmax(cut))]
        orb = orbit(g, H)
        Hg = tuple(h for h in H if gp[h][g] == g)
        stack.append((K | (1 << g), X, Hg))                  # include g
        Xr = X
        for g2 in orb:
            Xr |= 1 << g2
        if wmeet(ALL & ~Xr):
            stack.append((K, Xr, H))                         # exclude the whole H-orbit of g
        if stats['nodes'] % 200 == 0:
            print(json.dumps({'nodes': stats['nodes'], 'stack': len(stack), 'sdp': stats['sdp'], 'fast': stats['fast'],
                              'forced': stats['forced'], 'best': best, 'leaves_over_tau': len(leaves_over),
                              'H': len(H), 't': round(time.time() - t0, 1)}), flush=True)
    res = {'tau': tau, 'mu_total': float(mu.sum()), 'support': int(len(Q)), 'complete': not timed_out, 'best_found': best,
           'n_leaves_over_tau': len(leaves_over), 'leaves_over_tau': leaves_over[:200], 'stats': stats,
           'time': round(time.time() - t0, 1),
           'implied_uniform_lower_bound': (float(mu.sum()) / tau) if (not timed_out and not leaves_over) else None}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'leaves_over_tau'}), flush=True)


if __name__ == '__main__':
    main()
