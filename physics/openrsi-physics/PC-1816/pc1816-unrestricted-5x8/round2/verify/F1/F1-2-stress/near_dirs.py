#!/usr/bin/env python3
"""For every landscape point P (in W) take the ray from I/3 towards P and test,
at Frobenius distance r from I/3, which words of P's own claimed clique (plus
the I/3 clique) remain pairwise incompatible (independent dual separators);
report the maximum clique.  W is convex and contains I/3 and P, so these
points are in W.  Output: near_dirs.json.  Usage: near_dirs.py r1,r2 [labels]"""
import json
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep import Indep, dual_sep, load_kit_alice, G_from_json  # noqa: E402
from near_t import max_clique_small  # noqa: E402

L = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def bitset_clique(n, adj, tlim_s=120):
    nb = [0] * n
    for a in range(n):
        for b in range(n):
            if adj[a][b]:
                nb[a] |= 1 << b
    best = []
    tlim = time.time() + tlim_s
    def expand(R, P):
        nonlocal best
        if time.time() > tlim:
            return
        if len(R) > len(best):
            best = list(R)
        if len(R) + bin(P).count('1') <= len(best):
            return
        Q = P; cols = 0
        while Q:
            cols += 1; avail = Q
            while avail:
                v = (avail & -avail).bit_length() - 1
                avail &= ~nb[v] & ~(1 << v); Q &= ~(1 << v)
        if len(R) + cols <= len(best):
            return
        while P:
            v = (P & -P).bit_length() - 1
            expand(R + [v], P & nb[v])
            P &= ~(1 << v)
            if len(R) + bin(P).count('1') <= len(best):
                return
    expand([], (1 << n) - 1)
    return best, time.time() <= tlim


def main():
    rs = [float(x) for x in sys.argv[1].split(',')]
    outfn = os.path.join(HERE, sys.argv[3] if len(sys.argv) > 3 else 'near_dirs.json')
    C = load_kit_alice()
    I = Indep(C.alice)
    pts = {p['label']: p for p in json.load(open(os.path.join(L, 'pts_landscape2.json')))}
    cl = json.load(open(os.path.join(L, 'point_clique.json')))
    cl.update(json.load(open(os.path.join(L, 'point_clique_b.json'))))
    land = {r['label']: r for r in json.load(open(os.path.join(L, 'landscape.json')))}
    labels = sys.argv[2].split(',') if len(sys.argv) > 2 and sys.argv[2] != 'all' else \
        sorted([k for k in land if k in cl and k != 'I3'], key=lambda k: land[k]['integer_lower_pairwise_clique'])
    out = json.load(open(outfn)) if os.path.exists(outfn) else {}
    I3 = np.eye(3) / 3
    i3c = cl['I3']['clique']
    for lab in labels:
        P = G_from_json(pts[lab])
        D = (P - I3) / np.linalg.norm(P - I3)
        words = sorted(set(cl[lab]['clique']) | set(i3c))
        n = len(words)
        for r in rs:
            key = '%s@r=%g' % (lab, r)
            if key in out:
                continue
            G = I3 + r * D
            t0 = time.time()
            adj = [[False] * n for _ in range(n)]
            for a in range(n):
                for b in range(a + 1, n):
                    Ls, Ps = I.pair_gens(words[a], words[b])
                    Lr, Pb = I.gens_rows(Ls, Ps)
                    st, val, cert, delta, z = dual_sep(Lr, Pb, G)
                    if cert < -1e-9:
                        adj[a][b] = adj[b][a] = True
            best, complete = bitset_clique(n, adj)
            res = {'r': r, 'rel_t': r / float(np.linalg.norm(P - I3)), 'eig': np.linalg.eigvalsh(G).tolist(),
                   'claimed_lb_at_P': land[lab]['integer_lower_pairwise_clique'], 'n_words': n,
                   'max_clique': len(best), 'complete': complete, 'clique_words': [words[i] for i in best],
                   'time': round(time.time() - t0, 1)}
            out[key] = res
            print(key, {k: res[k] for k in ('rel_t', 'claimed_lb_at_P', 'n_words', 'max_clique', 'complete', 'time')}, flush=True)
            json.dump(out, open(outfn, 'w'), indent=1)


if __name__ == '__main__':
    main()
