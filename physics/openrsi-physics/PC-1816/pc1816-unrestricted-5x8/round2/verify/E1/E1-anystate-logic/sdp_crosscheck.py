#!/usr/bin/env python3
"""Numerical (cvxpy/Clarabel) cross-check of the E1 certificates in the
certificate's own ray reading (rays = (zeta^k)/sqrt3 from the 'bases' field).

For a word set T: residual(T, G) = min || sum_lines c_l v v^dag + sum_planes U X U^dag - G ||_F
over c >= 0, X PSD (eligible generators of T only).  Residual > 0 (clearly) means
G not in C(T) (T not excludable by one Bob setting at G); ~0 means excludable.
Checks:
  A. random sample of certified incompatible pairs + all 144 minimal heavy triples at G = I: residual > 0
  B. positive control: random sample of NON-listed (compatible) pairs at G = I: residual ~ 0
  C. Part II consistency: random G = I/3 + Z (trace 1); a word w of cert_W with Tr(H_w G) < 0 must have
     residual({w}, G) > 0; at G = I/3 all 18 words have residual ~ 0.
Single process.  Writes sdp_crosscheck.json.
"""
import itertools
import json
import os
import random
import sys
import time

import numpy as np
import cvxpy as cp

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
E1 = os.path.join(ROOT, 'round2/e57/unresolved')
HERE = os.path.dirname(os.path.abspath(__file__))
z6 = np.exp(1j * np.pi / 3)

P435 = json.load(open(os.path.join(E1, 'cert_P435.json')))
W = json.load(open(os.path.join(E1, 'cert_W.json')))
exps = [r for B in P435['bases'] for r in B]
rays = [np.array([z6 ** k for k in r]) / np.sqrt(3) for r in exps]

# lines: common perpendiculars, dedup numerically by incidence sets
lines = {}
for i, j in itertools.combinations(range(18), 2):
    v = np.conj(np.cross(rays[i], rays[j]))
    v = v / np.linalg.norm(v)
    inc = frozenset(s for s in range(18) if abs(np.vdot(v, rays[s])) < 1e-9)
    lines.setdefault(inc, v)
lines = list(lines.items())
assert len(lines) == 108
planes = []
for a in rays:
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    U = np.array([vh[1].conj(), vh[2].conj()]).T
    assert np.allclose(a.conj() @ U, 0)
    planes.append(U)


def contains(w, s):
    return w[s // 3] == s % 3


def eligible(T):
    Ls = [v for inc, v in lines if all(any(contains(w, s) for s in inc) for w in T)]
    Ps = [planes[s] for s in range(18) if all(contains(w, s) for w in T)]
    return Ls, Ps


def residual(T, G):
    Ls, Ps = eligible(T)
    if not Ls and not Ps:
        return float(np.linalg.norm(G))
    expr = 0
    cons = []
    if Ls:
        c = cp.Variable(len(Ls), nonneg=True)
        expr = expr + sum(c[q] * np.outer(v, v.conj()) for q, v in enumerate(Ls))
    for U in Ps:
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        expr = expr + U @ X @ U.conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(expr - G, 'fro')), cons)
    prob.solve(solver=cp.CLARABEL)
    return float(prob.value)


def herm(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    s3 = np.sqrt(3) * 1j
    H = np.array([[h00, x01 + y01 * s3, x02 + y02 * s3],
                  [0, h11, x12 + y12 * s3],
                  [0, 0, h22]], dtype=complex)
    H[1, 0], H[2, 0], H[2, 1] = np.conj(H[0, 1]), np.conj(H[0, 2]), np.conj(H[1, 2])
    return H


def main():
    t0 = time.time()
    rnd = random.Random(12345)
    out = {}
    S = [tuple(w) for w in P435['test_set']]
    I3 = np.eye(3)
    # A: certified incompatible pairs (sample) + heavy triples
    pairs = [tuple(p) for p in P435['incompatible_pairs']]
    samp = rnd.sample(pairs, 250)
    resA = [residual([S[i], S[j]], I3) for i, j in samp]
    out['A_incompatible_pairs_sampled'] = len(samp)
    out['A_min_residual'] = min(resA)
    print('A pairs: n=%d min residual %.3e (%.0fs)' % (len(samp), min(resA), time.time() - t0), flush=True)
    # heavy triples: recompute as cliques of weight > U in compat graph
    inc = set(pairs)
    n = len(S)
    wts = [int(x) for x in P435['weights']]
    adj = {v: set() for v in range(n)}
    for i, j in itertools.combinations(range(n), 2):
        if (i, j) not in inc:
            adj[i].add(j)
            adj[j].add(i)
    triples = [(i, j, k) for i in range(n) for j in adj[i] if j > i for k in adj[i] & adj[j] if k > j
               and wts[i] + wts[j] + wts[k] > 24]
    resT = [residual([S[i], S[j], S[k]], I3) for i, j, k in triples]
    out['A_heavy_triples'] = len(triples)
    out['A_heavy_min_residual'] = min(resT)
    print('A heavy triples: n=%d min residual %.3e (%.0fs)' % (len(triples), min(resT), time.time() - t0), flush=True)
    # B: compatible pairs (positive control)
    comp = [(i, j) for i in range(n) for j in adj[i] if j > i]
    sampc = rnd.sample(comp, min(150, len(comp)))
    resB = [residual([S[i], S[j]], I3) for i, j in sampc]
    out['B_compatible_pairs_sampled'] = len(sampc)
    out['B_max_residual'] = max(resB)
    print('B compatible pairs: n=%d max residual %.3e (%.0fs)' % (len(sampc), max(resB), time.time() - t0), flush=True)
    # also: compatible heavy-ish pairs where the 24-weight orbit is involved should not exist
    out['B_compat_pairs_total'] = len(comp)
    # C: Part II consistency
    tights = [(tuple(it['word']), herm(it['H'])) for it in W['tight']]
    r0 = [residual([w], I3 / 3) for w, _ in tights]
    out['C_residual_at_I3_max'] = max(r0)
    print('C at I/3: max residual %.3e' % max(r0), flush=True)
    worst = []
    for trial in range(40):
        Zr = rnd.gauss
        Z = np.array([[Zr(0, 1) + 1j * Zr(0, 1) for _ in range(3)] for _ in range(3)])
        Z = (Z + Z.conj().T) / 2
        Z = Z - np.trace(Z) / 3 * np.eye(3)
        Z = Z / np.linalg.norm(Z) * rnd.choice([0.01, 0.05, 0.1])
        G = np.eye(3) / 3 + Z
        vals = [(np.trace(H @ G).real, w) for w, H in tights]
        v, w = min(vals)
        assert v < 0, 'no tight dual negative at G (contradicts span)'
        r = residual([w], G)
        worst.append((r, float(v)))
    out['C_random_G_trials'] = len(worst)
    out['C_min_residual_of_violated_word'] = min(r for r, _ in worst)
    print('C random G: min residual of a violated word %.3e' % min(r for r, _ in worst), flush=True)
    out['time_s'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(HERE, 'sdp_crosscheck.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
