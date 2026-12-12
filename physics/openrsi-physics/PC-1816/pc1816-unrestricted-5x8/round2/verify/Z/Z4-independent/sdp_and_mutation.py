#!/usr/bin/env python3
"""Numerical cross-check (different method: primal cone-membership SDP with Clarabel)
and mutation tests of this folder's exact checker.

 1. For every certified pair (w1, w2) in the 15 pairsI files, solve the primal problem
      maximise t  s.t.  t*I = sum_l c_l v_l v_l^H + sum_a B_a Y_a B_a^H,  c >= 0, Y_a PSD,
      sum c_l + sum tr Y_a <= 1
    over all lines v = perp(a, b) (a in w1, b in w2, not parallel) and all planes a^perp
    (a in both words).  t > 0 would mean I is in the compatibility cone (one Bob setting
    could exclude both words).  Incompatibility <=> optimum t = 0.  Both ray conventions
    (rays = u and rays = conj(u)) are solved: at G = I they must agree (complex conjugation).
 2. Mutations: the exact checker must reject (a) each pair's H used for a different pair,
    (b) H + (|tr H| + 1)/3 * I (trace made nonnegative), (c) -I.
"""
import glob
import json
import os
import sys
from itertools import combinations

import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_pairsI_exact as E  # noqa: E402

from fractions import Fraction as Fr  # noqa: E402


def to_np(v):
    return np.array([E.to_c(z) for z in v])


def cone_t(rays1, rays2):
    lines = []
    planes = []
    for a in rays1:
        for b in rays2:
            c = np.cross(a, b)
            if np.linalg.norm(c) < 1e-10 * np.linalg.norm(a) * np.linalg.norm(b):
                # plane a^perp
                Q = np.eye(3) - np.outer(a, a.conj()) / np.vdot(a, a).real
                w, V = np.linalg.eigh(Q)
                planes.append(V[:, w > 0.5])
            else:
                v = np.conj(c)
                lines.append(v / np.linalg.norm(v))
    t = cp.Variable()
    cl = cp.Variable(len(lines), nonneg=True) if lines else None
    Ys = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    S = 0
    cons = []
    tot = 0
    if lines:
        S = S + sum(cl[i] * np.outer(v, v.conj()) for i, v in enumerate(lines))
        tot = tot + cp.sum(cl)
    for Y, B in zip(Ys, planes):
        S = S + B @ Y @ B.conj().T
        cons.append(Y >> 0)
        tot = tot + cp.real(cp.trace(Y))
    cons += [S == t * np.eye(3), tot <= 1]
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    return float(t.value), prob.status


def main():
    cfgs = {c['name']: c for c in json.load(open(E.CFG))}
    files = sorted(glob.glob(os.path.join(E.CERTDIR, 'pairsI_*.json')))
    summary = {}
    for f in files:
        d = json.load(open(f))
        cname = [n for n in cfgs if n.startswith(d['name'] + '_o')][0]
        bases, _ = E.build_exact_config(cfgs[cname])
        U = [[to_np(u) for u in B] for B in bases]
        tmax = {'rays=u': 0.0, 'rays=conj(u)': 0.0}
        statuses = set()
        words = [tuple(w) for w in d['words']]
        for w1, w2 in combinations(words, 2):
            for conv in tmax:
                r1 = [U[x][w1[x]] if conv == 'rays=u' else np.conj(U[x][w1[x]]) for x in range(len(w1))]
                r2 = [U[x][w2[x]] if conv == 'rays=u' else np.conj(U[x][w2[x]]) for x in range(len(w2))]
                t, st = cone_t(r1, r2)
                statuses.add(st)
                tmax[conv] = max(tmax[conv], t)
        # mutation tests (exact checker, rays = conj(u) with conj(H), as in check_pairsI_exact)
        pairs = d['pairs']
        rays = [[E.vconj(u) for u in B] for B in bases]

        def exact_ok(w1, w2, H):
            H = [[E.conj(H[i][j]) for j in range(3)] for i in range(3)]
            if not (H[0][0][0] + H[1][1][0] + H[2][2][0] < 0):
                return False
            for x1 in range(len(w1)):
                a = rays[x1][w1[x1]]
                for x2 in range(len(w2)):
                    b = rays[x2][w2[x2]]
                    c = E.cross(a, b)
                    if all(E.is_zero(z) for z in c):
                        if not E.psd_on_plane(H, a)[0]:
                            return False
                        continue
                    v = E.vconj(c)
                    if E.quad(H, v, v)[0] < 0:
                        return False
            return True
        n = len(pairs)
        mut_a = mut_b = mut_c = 0
        for i, P in enumerate(pairs):
            w1, w2 = P['pair']
            H = E.parse_H(P['H_pair'])
            Hother = E.parse_H(pairs[(i + 1) % n]['H_pair'])
            if exact_ok(w1, w2, Hother):
                mut_a += 1
            tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
            s = (abs(tr) + 1) / 3
            Hb = [[E.add(H[i2][j2], (s, Fr(0)) if i2 == j2 else E.Z0) for j2 in range(3)] for i2 in range(3)]
            if exact_ok(w1, w2, Hb):
                mut_b += 1
            Hc = [[(Fr(-1), Fr(0)) if i2 == j2 else E.Z0 for j2 in range(3)] for i2 in range(3)]
            if exact_ok(w1, w2, Hc):
                mut_c += 1
        summary[os.path.basename(f)] = {
            'config': cname, 'n_pairs': n,
            'sdp_max_t_over_pairs': tmax, 'sdp_statuses': sorted(statuses),
            'mutation_accepts': {'H_of_other_pair': mut_a, 'trace_made_nonneg': mut_b, 'minus_identity': mut_c},
        }
        print(os.path.basename(f), json.dumps(summary[os.path.basename(f)]), flush=True)
    json.dump(summary, open(os.path.join(HERE, 'results_sdp_mutation.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
