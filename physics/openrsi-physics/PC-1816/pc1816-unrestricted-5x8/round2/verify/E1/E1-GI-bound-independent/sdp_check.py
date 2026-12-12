#!/usr/bin/env python3
"""Numerical consistency check (own cvxpy formulation, Clarabel): distance from I
to cone(E(T)) = min ||sum_l lam_l v v^dag + sum_r B_r P_r B_r^dag - I||_F,
lam >= 0, P_r PSD (2x2 Hermitian).  ~0 means T jointly excludable at G = I.
Run on: all pairs of P435 that the certificates leave unrefuted, a random sample
of refuted pairs, the max-weight unrefuted sets found by check_bound.py.
Labels: numerical."""
import json
import os
import random
import sys
import time

import cvxpy as cp
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from zgeom import Config, rays_from_exponents, herm_from_cert  # noqa

SRC = os.path.join(HERE, '..', '..', '..', 'e57', 'unresolved')
z = np.exp(1j * np.pi / 3)


def tonum(v):
    x = np.array([a + b * z for (a, b) in v])
    return x / np.linalg.norm(x)


def dist(cfg, g):
    Ls = [tonum(cfg.lines[i]) for i in range(cfg.nlines) if g >> i & 1]
    Ps = []
    for r in range(18):
        if g >> (cfg.nlines + r) & 1:
            p, q = cfg.planes[r]
            B = np.stack([tonum(p), tonum(q)], axis=1)
            Qm, _ = np.linalg.qr(B)
            Ps.append(Qm)
    expr = 0
    cons = []
    if Ls:
        lam = cp.Variable(len(Ls), nonneg=True)
        for k, v in enumerate(Ls):
            expr = expr + lam[k] * np.outer(v, v.conj())
    for Qm in Ps:
        P = cp.Variable((2, 2), hermitian=True)
        cons.append(P >> 0)
        expr = expr + Qm @ P @ Qm.conj().T
    if not Ls and not Ps:
        return float(np.sqrt(3))
    prob = cp.Problem(cp.Minimize(cp.norm(expr - np.eye(3), 'fro')), cons)
    prob.solve(solver=cp.CLARABEL)
    return float(prob.value)


def main():
    d = json.load(open(os.path.join(SRC, 'cert_P435.json')))
    cfg = Config(rays_from_exponents(d['bases']))
    words = [tuple(w) for w in d['test_set']]
    gam = [cfg.gamma_word(w) for w in words]
    oks = [cfg.ok_mask(herm_from_cert(h)) for h in d['certs']]

    def ref(g):
        return any((g & ~m) == 0 for m in oks)
    n = len(words)
    unref, refd = [], []
    for i in range(n):
        for j in range(i + 1, n):
            (refd if ref(gam[i] & gam[j]) else unref).append((i, j))
    t0 = time.time()
    du = [dist(cfg, gam[i] & gam[j]) for (i, j) in unref]
    random.seed(7)
    samp = random.sample(refd, 300)
    dr = [dist(cfg, gam[i] & gam[j]) for (i, j) in samp]
    res = {'unrefuted_pairs': len(unref), 'unrefuted_pairs_max_dist': max(du),
           'unrefuted_pairs_n_dist_gt_1e-6': sum(1 for x in du if x > 1e-6),
           'refuted_pairs_sampled': len(samp), 'refuted_pairs_min_dist': min(dr),
           'time_s': round(time.time() - t0, 1)}
    # max-weight unrefuted sets reported by check_bound
    for tag in ['cert_P435', 'cert_I']:
        rr = json.load(open(os.path.join(HERE, 'res_%s.json' % tag)))
        dd = json.load(open(os.path.join(SRC, tag + '.json')))
        ws = [tuple(w) for w in rr['dfs']['argmax_words']]
        g = (1 << cfg.ngen) - 1
        for w in ws:
            g &= cfg.gamma_word(w)
        res['argmax_set_dist_' + tag] = dist(cfg, g)
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(HERE, 'res_sdp_check.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
