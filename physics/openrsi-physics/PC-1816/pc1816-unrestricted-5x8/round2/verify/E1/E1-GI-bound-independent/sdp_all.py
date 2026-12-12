#!/usr/bin/env python3
"""Numerical sweep (own cvxpy/Clarabel formulation from sdp_check.dist): distance
from I to cone(E(T)) for ALL 7182 certificate-refuted pairs and all 144 minimal
heavy triples of P435.  Expect clearly positive distances.  Label: numerical."""
import json
import os
import sys
import time
import warnings

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
warnings.filterwarnings('ignore')
from sdp_check import dist, SRC  # noqa
from zgeom import Config, rays_from_exponents, herm_from_cert  # noqa


def main():
    d = json.load(open(os.path.join(SRC, 'cert_P435.json')))
    cfg = Config(rays_from_exponents(d['bases']))
    words = [tuple(w) for w in d['test_set']]
    wts = [int(t) for t in d['weights']]
    gam = [cfg.gamma_word(w) for w in words]
    oks = [cfg.ok_mask(herm_from_cert(h)) for h in d['certs']]

    def ref(g):
        return any((g & ~m) == 0 for m in oks)
    n = len(words)
    adj = [0] * n
    refd = []
    for i in range(n):
        for j in range(i + 1, n):
            if ref(gam[i] & gam[j]):
                refd.append((i, j))
            else:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    heavy = []

    def rec(C, cand, w):
        if w > 24:
            if w - min(wts[i] for i in C) <= 24:
                heavy.append(list(C))
            return
        x = cand
        while x:
            low = x & -x
            j = low.bit_length() - 1
            x ^= low
            rec(C + [j], x & adj[j], w + wts[j])
    rec([], (1 << n) - 1, 0)
    t0 = time.time()
    dp = []
    for k, (i, j) in enumerate(refd):
        dp.append(dist(cfg, gam[i] & gam[j]))
        if k % 1000 == 0:
            print('pairs', k, round(time.time() - t0, 1), flush=True)
    dh = []
    for C in heavy:
        g = (1 << cfg.ngen) - 1
        for i in C:
            g &= gam[i]
        dh.append(dist(cfg, g))
    out = {'refuted_pairs': len(refd), 'refuted_pairs_min_dist': min(dp),
           'refuted_pairs_n_dist_lt_1e-4': sum(1 for x in dp if x < 1e-4),
           'heavy_triples': len(heavy), 'heavy_triples_min_dist': min(dh),
           'heavy_triples_n_dist_lt_1e-4': sum(1 for x in dh if x < 1e-4),
           'time_s': round(time.time() - t0, 1)}
    print(json.dumps(out, indent=1), flush=True)
    json.dump(out, open(os.path.join(HERE, 'res_sdp_all.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
