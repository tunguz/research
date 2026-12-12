#!/usr/bin/env python3
"""Random rays from I/3 into W (towards random convex combinations P of the
landscape boundary points, which lie in W by convexity), at Frobenius distance
r from I/3: maximum clique of pairwise-incompatible words in a union pool
(all near5 cliques, the I/3 clique, the segment / trine / b722 cliques), with
the independent pair test.  Usage: rand_dirs.py seed n r [outname]"""
import json
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep import Indep, dual_sep, load_kit_alice, G_from_json  # noqa: E402
from near_dirs import bitset_clique  # noqa: E402

L = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def main():
    seed, nd, r = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    outfn = os.path.join(HERE, sys.argv[4] if len(sys.argv) > 4 else 'rand_dirs_%d.json' % seed)
    C = load_kit_alice()
    I = Indep(C.alice)
    pts = {p['label']: p for p in json.load(open(os.path.join(L, 'pts_landscape2.json')))}
    cl = json.load(open(os.path.join(L, 'point_clique.json')))
    cl.update(json.load(open(os.path.join(L, 'point_clique_b.json'))))
    poolk = ['I3', 'near5_d334', 'near5_X0', 'near5_X8', 'near5_X10', 'near5_R1', 'near5_R6', 'seg0.3250',
             'trine0', 'trine1', 'b722_1', 'mid_X10']
    words = sorted(set(w for k in poolk for w in cl[k]['clique']))
    bnd = ['d334', 'X0', 'X8', 'X10', 'R1', 'R6', 'R14', 'R2', 'R3', 'R4', 'R5', 'R30', 'R20', 'R22', 'R23', 'R9', 'R13',
           'trine0', 'trine1', 'b722_1']
    rng = np.random.default_rng(seed)
    I3 = np.eye(3) / 3
    out = json.load(open(outfn)) if os.path.exists(outfn) else {}
    n = len(words)
    # precompute pair generator rows once (independent of G)
    t0 = time.time()
    pairrows = {}
    for a in range(n):
        for b in range(a + 1, n):
            Ls, Ps = I.pair_gens(words[a], words[b])
            pairrows[(a, b)] = I.gens_rows(Ls, Ps)
    print('pool', n, 'pairs', len(pairrows), 'prep %.0fs' % (time.time() - t0), flush=True)
    for k in range(nd):
        key = 'seed%d_%d' % (seed, k)
        kk = int(rng.integers(1, 4))
        sel = rng.choice(len(bnd), kk, replace=False)
        lam = rng.dirichlet(np.ones(kk))
        P = sum(l * G_from_json(pts[bnd[s]]) for l, s in zip(lam, sel))
        if key in out:
            continue
        D = (P - I3) / np.linalg.norm(P - I3)
        G = I3 + r * D
        t1 = time.time()
        adj = [[False] * n for _ in range(n)]
        for (a, b), (Lr, Pb) in pairrows.items():
            st, val, cert, d, z = dual_sep(Lr, Pb, G)
            if cert < -1e-9:
                adj[a][b] = adj[b][a] = True
        best, complete = bitset_clique(n, adj, tlim_s=120)
        res = {'mix': {bnd[s]: float(l) for l, s in zip(lam, sel)}, 'r': r, 'eig': np.linalg.eigvalsh(G).tolist(),
               'n_pool': n, 'max_clique': len(best), 'complete': complete, 'clique_words': [words[i] for i in best],
               'time': round(time.time() - t1, 1)}
        out[key] = res
        print(key, res['mix'], 'clique', len(best), complete, res['time'], flush=True)
        json.dump(out, open(outfn, 'w'), indent=1)


if __name__ == '__main__':
    main()
