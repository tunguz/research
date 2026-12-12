#!/usr/bin/env python3
"""Numerical (SDP) test of the sign-orbit triangle lemma itself, written independently of
the C3 code.

Physics convention (derived from scratch): |psi> = sum M_ij |i>|j>, Alice projector |phi><phi|,
Bob effect B.  p = 0  iff  B (M^T conj(phi)) = 0.  With C_b = conj(M) B_b M^T we get
C_b conj(phi) = 0 and sum_b C_b = conj(M M^dag) =: G.  So a word w = (phi_x)_x excluded by a
Bob POVM forces  G  in  K_w = sum_x PSD(a_x^perp),  a_x = conj(phi_x)  (no invertibility needed
for this direction).  The lemma claims G not in K_w for w = (e_k; column o_j of D_s O, s=1..4)
whenever |o_k| sqrt(g_k) > |o_i| sqrt(g_i) + |o_j'| sqrt(g_j').

Tests
 B: S5 configurations of real seeds with EMPTY polygon, random (non-diagonal, complex) G,
    including near-singular G: the strictly violated row exists, SDP distance(G, K_w) > 0, the
    explicit diagonal certificate H passes (PSD on all 5 planes, tr(GH) < 0, value matches
    -g_k + S^2/|o_k|^2).
 C: random complex unit vectors o, random diagonal phase copies (4 copies), random G with the
    triangle condition: SDP distance > 0 (looking for a counterexample).  Controls: cases with
    the condition violated, to show the SDP does report membership when it holds.
"""
import json
import sys
import time

import numpy as np
import cvxpy as cp

SIGNS = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]


def perp_basis(a):
    a = a / np.linalg.norm(a)
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    V = np.array([vh[1].conj(), vh[2].conj()]).T     # columns y with a^dag y = 0
    assert np.max(np.abs(a.conj() @ V)) < 1e-12
    return V


def cone_distance(G, avecs):
    Vs = [perp_basis(a) for a in avecs]
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Vs]
    S = sum(V @ X @ V.conj().T for V, X in zip(Vs, Xs))
    prob = cp.Problem(cp.Minimize(cp.norm(G - S, 'fro')), [X >> 0 for X in Xs])
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        prob.solve(solver=cp.SCS, eps=1e-9)
    return float(prob.value)


def dual_separation(G, avecs):
    """max -tr(GH) s.t. V^dag H V >= 0 on all planes, ||H||_F <= 1."""
    Vs = [perp_basis(a) for a in avecs]
    H = cp.Variable((3, 3), hermitian=True)
    cons = [V.conj().T @ H @ V >> 0 for V in Vs] + [cp.norm(H, 'fro') <= 1]
    prob = cp.Problem(cp.Maximize(-cp.real(cp.trace(G @ H))), cons)
    prob.solve(solver=cp.CLARABEL)
    return float(prob.value)


def lemma_H(absv, g, k):
    i, j = [l for l in range(3) if l != k]
    S = absv[i] * np.sqrt(g[i]) + absv[j] * np.sqrt(g[j])
    h = np.zeros(3)
    h[k] = -1.0
    # optimal h for g_i, g_j > 0 ; if some g is ~0 use a large finite value
    for l in (i, j):
        if absv[l] < 1e-15:
            h[l] = 1e-9          # o_l = 0: the constraint does not involve h_l; keep it tiny
        elif g[l] > 1e-14:
            h[l] = absv[l] / np.sqrt(g[l]) * S / absv[k] ** 2
        else:
            h[l] = 1e6           # g_l = 0: h_l g_l = 0 anyway
    # rescale to make the constraint hold exactly (|o_i|^2/h_i + |o_j|^2/h_j <= |o_k|^2)
    c = absv[i] ** 2 / h[i] + absv[j] ** 2 / h[j]
    if c > absv[k] ** 2:
        h[i] *= c / absv[k] ** 2
        h[j] *= c / absv[k] ** 2
    return np.diag(h), -g[k] + S ** 2 / absv[k] ** 2


def check_H(H, G, avecs):
    mins = [float(np.min(np.linalg.eigvalsh(perp_basis(a).conj().T @ H @ perp_basis(a)))) for a in avecs]
    return min(mins), float(np.real(np.trace(G @ H)))


def rand_G(rng, kind):
    if kind == 'full':
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        G = A @ A.conj().T
    elif kind == 'rank2':
        A = rng.normal(size=(3, 2)) + 1j * rng.normal(size=(3, 2))
        G = A @ A.conj().T + 1e-6 * np.eye(3)
    elif kind == 'rank1':
        A = rng.normal(size=(3, 1)) + 1j * rng.normal(size=(3, 1))
        G = A @ A.conj().T + 1e-6 * np.eye(3)
    elif kind == 'diag':
        G = np.diag(rng.exponential(size=3)).astype(complex)
    return G / np.real(np.trace(G))


def violated_row(absO, g):
    x = np.sqrt(np.maximum(g, 0))
    best = None
    for j in range(3):
        o = absO[:, j]
        for k in range(3):
            i, jj = [l for l in range(3) if l != k]
            m = o[k] * x[k] - o[i] * x[i] - o[jj] * x[jj]
            if best is None or m > best[0]:
                best = (m, j, k)
    return best


def part_B(fam_dir, rng, nseeds=20, nG=5):
    seeds = json.load(open(fam_dir + '/data/seeds_real120.json'))
    tri = json.load(open(fam_dir + '/data/tri_cover_real120.json'))
    empties = [r['index'] for r in tri if r['region_empty']]
    pick = rng.choice(empties, size=min(nseeds, len(empties)), replace=False)
    out = []
    kinds = ['full', 'rank2', 'rank1', 'diag', 'full']
    for si in pick:
        s = seeds[int(si)]
        O = np.array(s['int_matrix'], dtype=float) / s['n']
        absO = np.abs(O)
        for t in range(nG):
            kind = kinds[t % len(kinds)]
            G = rand_G(rng, kind)
            g = np.real(np.diag(G))
            m, j, k = violated_row(absO, g)
            phis = [np.eye(3, dtype=complex)[k]] + [np.diag(np.array(d, dtype=complex)) @ O[:, j].astype(complex) for d in SIGNS]
            avecs = [p.conj() for p in phis]
            d = cone_distance(G, avecs)
            sep = dual_separation(G, avecs)
            H, val = lemma_H(absO[:, j], g, k)
            minpsd, trGH = check_H(H, G, avecs)
            out.append({'seed': int(si), 'n': s['n'], 'Gkind': kind, 'margin': float(m), 'col': j, 'k': k,
                        'sdp_distance': d, 'dual_separation': sep, 'H_min_eig_on_planes': minpsd,
                        'trGH': trGH, 'trGH_formula': float(val)})
    return out


def rand_unit(rng):
    v = rng.normal(size=3) + 1j * rng.normal(size=3)
    return v / np.linalg.norm(v)


def part_C(rng, ntests=150, ncontrol=40):
    out = []
    tries = 0
    while len(out) < ntests and tries < 100000:
        tries += 1
        o = rand_unit(rng)
        G = rand_G(rng, ['full', 'rank2', 'diag'][tries % 3])
        g = np.real(np.diag(G))
        absv = np.abs(o)
        k = int(rng.integers(3))
        i, j = [l for l in range(3) if l != k]
        m = absv[k] * np.sqrt(g[k]) - absv[i] * np.sqrt(g[i]) - absv[j] * np.sqrt(g[j])
        if m < 1e-3:
            continue
        ds = [np.ones(3, dtype=complex)] + [np.array([1, np.exp(2j * np.pi * rng.random()), np.exp(2j * np.pi * rng.random())]) for _ in range(3)]
        phis = [np.eye(3, dtype=complex)[k]] + [d * o for d in ds]
        avecs = [p.conj() for p in phis]
        dist = cone_distance(G, avecs)
        H, val = lemma_H(absv, g, k)
        minpsd, trGH = check_H(H, G, avecs)
        out.append({'margin': float(m), 'sdp_distance': dist, 'H_min_eig_on_planes': minpsd, 'trGH': trGH})
    controls = []
    tries = 0
    while len(controls) < ncontrol and tries < 100000:
        tries += 1
        o = rand_unit(rng)
        G = rand_G(rng, 'full')
        g = np.real(np.diag(G))
        absv = np.abs(o)
        k = int(rng.integers(3))
        i, j = [l for l in range(3) if l != k]
        m = absv[k] * np.sqrt(g[k]) - absv[i] * np.sqrt(g[i]) - absv[j] * np.sqrt(g[j])
        if m > -1e-2:
            continue
        ds = [np.ones(3, dtype=complex)] + [np.array([1, np.exp(2j * np.pi * rng.random()), np.exp(2j * np.pi * rng.random())]) for _ in range(3)]
        phis = [np.eye(3, dtype=complex)[k]] + [d * o for d in ds]
        avecs = [p.conj() for p in phis]
        controls.append({'margin': float(m), 'sdp_distance': cone_distance(G, avecs)})
    return out, controls


if __name__ == '__main__':
    fam_dir = sys.argv[1]
    rng = np.random.default_rng(20261206)
    t0 = time.time()
    B = part_B(fam_dir, rng)
    print('Part B: tests', len(B))
    print('  min margin', min(r['margin'] for r in B), ' (must be > 0: polygon empty => strict violation)')
    print('  min SDP distance', min(r['sdp_distance'] for r in B), ' min dual separation', min(r['dual_separation'] for r in B))
    print('  min H eig on planes', min(r['H_min_eig_on_planes'] for r in B), ' max tr(GH)', max(r['trGH'] for r in B),
          ' max |trGH - formula|', max(abs(r['trGH'] - r['trGH_formula']) for r in B))
    C, ctrl = part_C(rng)
    print('Part C: tests', len(C), 'min SDP distance', min(r['sdp_distance'] for r in C),
          'min H eig', min(r['H_min_eig_on_planes'] for r in C), 'max trGH', max(r['trGH'] for r in C))
    cd = sorted(r['sdp_distance'] for r in ctrl)
    print('Controls (condition violated):', len(ctrl), 'fraction with distance < 1e-6:', sum(1 for x in cd if x < 1e-6) / max(1, len(cd)),
          'distances quartiles', cd[0], cd[len(cd) // 2], cd[-1])
    print('time', time.time() - t0)
    json.dump({'B': B, 'C': C, 'controls': ctrl}, open(sys.argv[2], 'w'), indent=1)
