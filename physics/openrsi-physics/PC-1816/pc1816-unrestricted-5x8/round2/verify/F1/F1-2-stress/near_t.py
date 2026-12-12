#!/usr/bin/env python3
"""Stress test of 'the cover number jumps from 7 to at least 10 immediately
off I/3': along each of the six near5 rays G_t = I/3 + t (D - I/3) (D the
boundary point used by the track, recovered from the near5 G), test the
claimed near5 clique words for pairwise incompatibility at smaller t, and
report the largest sub-clique still certified (independent dual separators).
Optionally (--pool N) run a max-clique search over the N heaviest dual words of
the track's near5 CG run plus the clique words.  Output: near_t.json"""
import itertools
import json
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep import Indep, dual_sep, load_kit_alice, G_from_json  # noqa: E402

L = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def max_clique_small(n, adj):
    best = []
    def rec(R, P):
        nonlocal best
        if len(R) > len(best):
            best = list(R)
        if len(R) + len(P) <= len(best):
            return
        for i, v in enumerate(P):
            if len(R) + len(P) - i <= len(best):
                return
            rec(R + [v], [u for u in P[i + 1:] if adj[v][u]])
    rec([], list(range(n)))
    return best


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('--dirs', default='near5_d334,near5_X8,near5_X10,near5_R6,near5_X0,near5_R1')
    ap.add_argument('--ts', default='0.05,0.02,0.01,0.005,0.002,0.001,0.0005')
    ap.add_argument('--pool', type=int, default=0)
    ap.add_argument('--out', default='near_t.json')
    args = ap.parse_args()
    C = load_kit_alice()
    I = Indep(C.alice)
    pts = {p['label']: p for p in json.load(open(os.path.join(L, 'pts_landscape2.json')))}
    clb = json.load(open(os.path.join(L, 'point_clique_b.json')))
    cla = json.load(open(os.path.join(L, 'point_clique.json')))
    i3clique = cla['I3']['clique']
    mus = {}
    if args.pool:
        for line in open(os.path.join(L, 'cg_land4_near.jsonl')):
            r = json.loads(line)
            mus[r['label']] = r.get('mu_support', [])
    outfn = os.path.join(HERE, args.out)
    out = json.load(open(outfn)) if os.path.exists(outfn) else {}
    I3 = np.eye(3) / 3
    for lab in args.dirs.split(','):
        G5 = G_from_json(pts[lab])
        Dd = (G5 - I3) / 0.05
        words = list(clb[lab]['clique'])
        if args.pool:
            ws = [int(w) for w, m in sorted(mus[lab], key=lambda x: -x[1])[:args.pool]]
            words = sorted(set(words) | set(ws) | set(i3clique))
        for t in [float(x) for x in args.ts.split(',')]:
            key = '%s@%g%s' % (lab, t, '_pool%d' % args.pool if args.pool else '')
            if key in out:
                continue
            G = I3 + t * Dd
            ev = np.linalg.eigvalsh(G)
            t0 = time.time()
            n = len(words)
            adj = [[False] * n for _ in range(n)]
            certs = {}
            for a in range(n):
                for b in range(a + 1, n):
                    Ls, Ps = I.pair_gens(words[a], words[b])
                    Lr, Pb = I.gens_rows(Ls, Ps)
                    st, val, cert, delta, z = dual_sep(Lr, Pb, G)
                    certs[(a, b)] = cert
                    if cert < -1e-9:
                        adj[a][b] = adj[b][a] = True
            best = max_clique_small(n, adj) if n <= 40 else None
            if best is None:
                # greedy + bitset clique for larger pools
                sys.setrecursionlimit(10000)
                nb = [0] * n
                for a in range(n):
                    for b in range(n):
                        if adj[a][b]:
                            nb[a] |= 1 << b
                best = []
                tlim = time.time() + 240
                def expand(R, P):
                    nonlocal best
                    if time.time() > tlim:
                        return
                    if len(R) > len(best):
                        best = list(R)
                    if len(R) + bin(P).count('1') <= len(best):
                        return
                    # greedy colouring bound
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
                complete = time.time() <= tlim
            else:
                complete = True
            cl_certs = [certs[(min(a, b), max(a, b))] for a, b in itertools.combinations(best, 2)]
            res = {'t': t, 'eig': ev.tolist(), 'dist_from_I3_fro': float(np.linalg.norm(G - I3)),
                   'n_words': n, 'n_incompatible_pairs': int(sum(adj[a][b] for a in range(n) for b in range(a + 1, n))),
                   'max_clique': len(best), 'clique_complete': complete,
                   'clique_words': [words[i] for i in best],
                   'clique_min_margin': float(-max(cl_certs)) if cl_certs else None,
                   'time': round(time.time() - t0, 1)}
            out[key] = res
            print(key, {k: res[k] for k in ('eig', 'n_words', 'n_incompatible_pairs', 'max_clique', 'clique_complete', 'clique_min_margin', 'time')}, flush=True)
            json.dump(out, open(outfn, 'w'), indent=1)


if __name__ == '__main__':
    main()
