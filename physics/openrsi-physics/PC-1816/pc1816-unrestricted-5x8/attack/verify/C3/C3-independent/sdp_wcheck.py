#!/usr/bin/env python3
"""Independent NUMERICAL cross-check of W-emptiness by a primal SDP over ALL
words (does not use the track's word selection or H matrices).

For a configuration with real rays, W = {G >= 0, tr G = 1 : for every word w,
G in sum_x PSD(a_{x,w_x}^perp)} (real G suffices: real parts of a complex
decomposition are again a decomposition).  We solve
    delta* = min delta  s.t.  G >= 0, tr G = 1,
             G = sum_x U_x R_{w,x} U_x^T + E_w   (all words w),
             R_{w,x} 2x2 PSD,  |E_w|_ij <= delta (elementwise)
delta* = 0 iff W nonempty; delta* > 0 iff W empty.  For the certified seeds the
exact certificate implies delta* >= 1/sum_j ||H_j||_1 (entrywise l1); we report
that bound too.  Positive control: seed 0 (the (1,2,2)/3 real analogue), where
W is nonempty, must give delta* ~ 0.
Usage: python sdp_wcheck.py SHARD NSHARDS
"""
import json
import os
import sys
from itertools import product
from fractions import Fraction

import numpy as np
import cvxpy as cp

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/'
HERE = os.path.dirname(os.path.abspath(__file__))
IJ = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]


def config_rays(M):
    bases = [[(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    for s, t in product((1, -1), repeat=2):
        D = (1, s, t)
        bases.append([tuple(D[i] * M[i][j] for i in range(3)) for j in range(3)])
    out, keys = [], []
    for B in bases:
        k = frozenset(tuple(np.round(np.array(v) / np.linalg.norm(v) * np.sign([x for x in v if x][0]), 9)) for v in B)
        if k not in keys:
            keys.append(k)
            out.append([np.array(v, float) / np.linalg.norm(v) for v in B])
    return out


def perp(a):
    # orthonormal basis of a^perp
    _, _, Vt = np.linalg.svd(a.reshape(1, 3))
    return Vt[1], Vt[2]


def solve(bases):
    nx = len(bases)
    words = list(product(range(3), repeat=nx))
    nw = len(words)
    Ap = np.zeros((6, nw, nx)); Aq = np.zeros((6, nw, nx)); Ar = np.zeros((6, nw, nx))
    UV = [[perp(bases[x][o]) for o in range(3)] for x in range(nx)]
    for wi, w in enumerate(words):
        for x, o in enumerate(w):
            u, v = UV[x][o]
            uu, vv, uv = np.outer(u, u), np.outer(v, v), np.outer(u, v) + np.outer(v, u)
            for k, (i, j) in enumerate(IJ):
                Ap[k, wi, x] = uu[i, j]; Aq[k, wi, x] = uv[i, j]; Ar[k, wi, x] = vv[i, j]
    G = cp.Variable((3, 3), symmetric=True)
    P = cp.Variable((nw, nx)); Q = cp.Variable((nw, nx)); R = cp.Variable((nw, nx))
    E = cp.Variable((nw, 6)); d = cp.Variable()
    cons = [G >> 0, cp.trace(G) == 1, cp.abs(E) <= d]
    cons.append(cp.SOC(cp.vec(P + R, order='C'), cp.vstack([2 * cp.vec(Q, order='C'), cp.vec(P - R, order='C')]), axis=0))
    for k, (i, j) in enumerate(IJ):
        expr = cp.sum(cp.multiply(Ap[k], P) + cp.multiply(Aq[k], Q) + cp.multiply(Ar[k], R), axis=1) + E[:, k]
        cons.append(expr == G[i, j])
    prob = cp.Problem(cp.Minimize(d), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception as e:  # fall back
        prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
    return prob.status, float(d.value) if d.value is not None else None, (G.value.tolist() if G.value is not None else None), nw


def main():
    shard, nsh = int(sys.argv[1]), int(sys.argv[2])
    seeds = json.load(open(FAM + 'seeds_real120.json'))
    certs = json.load(open(FAM + 'wcert_cfg_real_S5_W.json'))
    byidx = {int(k.split('_')[1].split(':')[0]): v for k, v in certs.items()}
    out = os.path.join(HERE, 'sdp_wcheck_%d.jsonl' % shard)
    done = set()
    if os.path.exists(out):
        for line in open(out):
            done.add(json.loads(line)['idx'])
    for idx in range(len(seeds)):
        if idx % nsh != shard or idx in done:
            continue
        s = seeds[idx]
        bases = config_rays(s['int_matrix'])
        st, dval, Gv, nw = solve(bases)
        lb = None
        if idx in byidx:
            c = byidx[idx]
            l1 = sum(abs(Fraction(z)) for H in c['H'] for row in H for z in row)
            S = -sum(np.array([[float(Fraction(z)) for z in row] for row in H]) for H in c['H'])
            lb = float(np.linalg.eigvalsh(S).min()) / float(l1)  # lambda_min(-sum H)/sum_j ||H_j||_1
        rec = {'idx': idx, 'n': s['n'], 'n_bases': len(bases), 'n_words': nw, 'status': st,
               'delta_star': dval, 'cert_lower_bound': lb, 'G': Gv}
        with open(out, 'a') as f:
            f.write(json.dumps(rec) + '\n')
        print(idx, s['n'], len(bases), st, dval, lb, flush=True)


if __name__ == '__main__':
    main()
