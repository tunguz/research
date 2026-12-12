#!/usr/bin/env python3
"""Is the stored (irreproducible) bound 11.0 for [0,1,2,3,4,10,16] possible?
Every Farley bound with weights supported on the 400-word subset U400 (the
track's Random(7) second sample) is <= frac(U400).  (a) count words of U400
that no Bob POVM can exclude (dead: then frac = inf and any bound is valid);
(b) otherwise run column generation on U400 without early stop: the
restricted-master LP value is an upper bound on frac(U400) (genuine columns:
explicit projective masks, attainable singletons, SDP-feasible closures)."""
import json, os, random, sys, time, warnings
warnings.filterwarnings('ignore')
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import robust_recheck as RR
from common import alice_from, Config, PC, maximal_masks
from cgx import max_weight_feasible_partial, closure_of

def main():
    idx = tuple(int(t) for t in sys.argv[1].split(","))
    C = Config(alice_from('e57', idx)); nb = len(C.words)
    cone = PC.Cone(C, None)
    rng = random.Random(7)
    Us = [sorted(rng.sample(range(nb), s)) for s in (250, 400, 700)]
    U = Us[int(sys.argv[2])]
    elig = {}
    for w in U:
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                e |= 1 << g
        elig[w] = e
    rc = RR.make_robust_cone(C)
    dead = [w for w in U if elig[w] == 0 or not cone.feasible(elig[w])]
    dead_cert = [w for w in dead if not rc.feasible(elig[w])]
    out = {'idx': idx, 'dead_in_U400_sdp': len(dead), 'dead_in_U400_certified': len(dead_cert),
           'dead_examples': [list(C.words[w]) for w in dead[:5]]}
    print(out, flush=True)
    # column generation on U400 to convergence
    Umask = 0
    for w in U:
        Umask |= 1 << w
    cols = maximal_masks([m & Umask for m in C.candidate_masks(include_free=False)] + [1 << w for w in U])
    pos = {w: i for i, w in enumerate(U)}
    def compress(m):
        o = 0; x = m & Umask
        while x:
            low = x & -x; o |= 1 << pos[low.bit_length() - 1]; x ^= low
        return o
    t0 = time.time(); best = 0.0; hist = []; status = 'iter-cap'
    for it in range(400):
        tstar, muU = PC.lp_dual([compress(c) for c in cols], len(U))
        mu = np.zeros(nb)
        for w, i in pos.items():
            mu[w] = muU[i]
        found, W, nodes, comp = max_weight_feasible_partial(C, mu, cone, 1.0, 400_000)
        if comp:
            best = max(best, tstar / max(1.0, W))
        hist.append((it, round(tstar, 5), round(W, 5), comp))
        if found is None:
            status = 'converged' if comp else 'node-limit'
            break
        T, E = found
        cols = maximal_masks(cols + [closure_of(E, cone, nb) & Umask])
        if time.time() - t0 > 240:
            status = 'time-limit'; break
    out.update({'cg_status': status, 'final_restricted_lp': tstar, 'best_farley': best, 'iters': len(hist),
                'hist_tail': hist[-6:], 'hist_head': hist[:4], 'time': time.time() - t0})
    print(out, flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'check_subset_%s_%s.json' % (sys.argv[1].replace(',', '-'), sys.argv[2])), 'w'), indent=1, default=RR._js)

if __name__ == '__main__':
    main()
