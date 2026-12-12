#!/usr/bin/env python3
"""Fixed-marginal version of the generator B&B (cross-check and per-point
bound): decides whether some word set feasible AT G (G in cone(elig T)) has
mu-weight >= tau, using the stabiliser of G for orbital branching.
max weight < tau at G  =>  fractional cover at G >= sum(mu)/tau.
Usage: gf_fixed.py mu.npy tau out.json label [minutes]   (label from pts_landscape2.json or I3)"""
import json, sys, time
import numpy as np
from fl_common import *

def main():
    mu = np.load(sys.argv[1]); tau = float(sys.argv[2]); out = sys.argv[3]; lab = sys.argv[4]
    minutes = float(sys.argv[5]) if len(sys.argv) > 5 else 20
    S = Setup(); sym = S.symmetries()
    if lab == 'I3':
        G = np.eye(3) / 3
    else:
        P = {p['label']: p for p in json.load(open('pts_landscape2.json'))}
        G = np.array([[complex(*z) for z in row] for row in P[lab]['G']]); G = G / np.trace(G).real
    stab = [k for k, s in enumerate(sym) if np.linalg.norm(S.act_G(s, G) - G) < 1e-7]
    gp = [s['gen_perm'] for s in sym]
    fc = FastCone(S, 3 * G)
    Q = np.nonzero(mu > 1e-12)[0]; muQ = mu[Q]; hitQ = S.mask_bool[:, Q]
    ALL = (1 << S.ng) - 1
    def meets(E):
        return fc.feasible(E)
    def orbit(g, H):
        return set(gp[h][g] for h in H)
    t0 = time.time(); best = 0.0; leaves = []; nodes = 0; timed_out = False
    stack = [(0, 0, tuple(stab))]
    while stack:
        K, X, H = stack.pop(); E = ALL & ~X
        TK = np.ones(len(Q), dtype=bool)
        for g in S.gen_list(K): TK &= hitQ[g]
        b = float(muQ[TK].sum())
        if b < tau - 1e-12: continue
        changed = True
        while changed and b >= tau - 1e-12:
            changed = False
            for g in S.gen_list(E & ~K):
                if not (~hitQ[g] & TK).any(): continue
                if not meets(E & ~(1 << g)):
                    for g2 in orbit(g, H):
                        if not (K >> g2) & 1:
                            K |= 1 << g2; TK &= hitQ[g2]
                    b = float(muQ[TK].sum()); changed = True
                    if b < tau - 1e-12: break
        if b < tau - 1e-12: continue
        nodes += 1
        if time.time() - t0 > minutes * 60:
            timed_out = True; break
        fl = S.gen_list(E & ~K)
        cut = (~hitQ[fl][:, TK]) @ muQ[TK] if fl else np.zeros(0)
        if not fl or cut.max() <= 1e-15:
            best = max(best, b); leaves.append(b); continue
        g = fl[int(np.argmax(cut))]
        Hg = tuple(h for h in H if gp[h][g] == g)
        stack.append((K | (1 << g), X, Hg))
        Xr = X
        for g2 in orbit(g, H): Xr |= 1 << g2
        if meets(ALL & ~Xr): stack.append((K, Xr, H))
    res = {'label': lab, 'tau': tau, 'stab': len(stab), 'complete': not timed_out, 'nodes': nodes, 'n_leaves_over_tau': len(leaves),
           'max_leaf_weight': best, 'cone_tests': fc.nsdp, 'time': round(time.time() - t0, 1),
           'fractional_lower_bound_at_G': (float(mu.sum()) / tau) if (not timed_out and not leaves) else None}
    print(json.dumps(res), flush=True)
    with open(out, 'a') as f:
        f.write(json.dumps(res) + '\n')

if __name__ == '__main__':
    main()
