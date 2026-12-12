#!/usr/bin/env python3
"""Implementation probe (not a test of the theorem): frames.py's select_triangle classifies a
frame as 'tied' when max c lies within tie_tol = 1e-9 of 1/2.  At s1 = s2+s3 a frame whose
max c exceeds 1/2 by ~1e-11 (mathematically STRICT) but which contains a tiny vector with
c = 0.2 is then handled by the tie-break branch, which may select the c = 0.2 vector.
We build such an Alice frame and a genuinely tied Bob frame and check whether the
implementation (copied unchanged into ./repro) returns an orthogonal (Born-zero) pair,
while the exact construction (strict vector for Alice) gives a positive one.
Writes results/edge_tolerance.json.
"""
import json
import os
import sys
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import frames as F  # noqa: E402  (unchanged copy of the track's frames.py)


def to_c2(r4):           # frames.py ordering: (Re u1, Re u2, Im u1, Im u2)
    return np.array([r4[0] + 1j * r4[2], r4[1] + 1j * r4[3]])


def to_r4(u):
    return np.array([u[0].real, u[1].real, u[0].imag, u[1].imag])


def sqrtm_inv(G):
    w, V = np.linalg.eigh((G + G.conj().T) / 2)
    return (V / np.sqrt(w)) @ V.conj().T


def main():
    s = np.array([2.0, 1.0, 1.0]) / np.sqrt(6.0)       # exact tie up to rounding
    s[0] = s[1] + s[2]
    D = np.diag(s)
    # functional select_triangle will draw (rng=None -> default_rng(0), first draw)
    f = np.random.default_rng(0).normal(size=4)
    fhat = f / np.linalg.norm(f)
    ehat_f = to_c2(fhat)                                # unit complex vector along f
    # direction for Alice's tiny vector: angle 50 deg from fhat inside span{fhat, g},
    # with g real-orthogonal to fhat AND to i*fhat
    rng = np.random.default_rng(1)
    g = rng.normal(size=4)
    i_f = to_r4(1j * ehat_f)
    for b in (fhat, i_f / np.linalg.norm(i_f)):
        g -= (g @ b) * b
    g /= np.linalg.norm(g)
    th = np.deg2rad(50)
    ehat = to_c2(np.cos(th) * fhat + np.sin(th) * g)    # unit
    u_e = 2 * ehat                                      # |u_e| = 2  ->  c = 1/5
    # Bob's vector orthogonal to (1, u_e): u_B = -ehat/2 + (sqrt3/2) w, w complex-orth to ehat,
    # choose w maximizing f(w)
    cands = []
    for _ in range(2000):
        w = rng.normal(size=2) + 1j * rng.normal(size=2)
        w -= np.vdot(ehat, w) * ehat
        w /= np.linalg.norm(w)
        uB = -0.5 * ehat + np.sqrt(3) / 2 * w
        cands.append((to_r4(uB) @ f, uB))
    fB, u_B = max(cands, key=lambda t: t[0])
    assert abs(1 + np.vdot(u_e, u_B)) < 1e-12 and fB > 0
    # Bob tied frame: LP over unit u's with f(u) < f(u_B), plus u_B, maximize weight of u_B
    U = [u_B]
    while len(U) < 60:
        z = rng.normal(size=2) + 1j * rng.normal(size=2)
        z /= np.linalg.norm(z)
        if to_r4(z) @ f < fB - 1e-3:
            U.append(z)
    U = np.array(U)
    rows = [np.ones(len(U)), U[:, 0].real, U[:, 0].imag, U[:, 1].real, U[:, 1].imag,
            np.abs(U[:, 0]) ** 2, np.abs(U[:, 1]) ** 2,
            (U[:, 0] * U[:, 1].conj()).real, (U[:, 0] * U[:, 1].conj()).imag]
    rhs = [s[0], 0, 0, 0, 0, s[1], s[2], 0, 0]
    c = np.zeros(len(U)); c[0] = -1
    res = linprog(c, A_eq=np.array(rows), b_eq=np.array(rhs), bounds=[(0, None)] * len(U), method='highs')
    assert res.status == 0 and res.x[0] > 1e-6, res
    keep = res.x > 1e-12
    wB, UB = res.x[keep], U[keep]
    VB = np.sqrt(wB)[:, None] * np.concatenate([np.ones((len(wB), 1)), UB], axis=1)
    VB = VB @ np.eye(3)
    # exact fix-up so VB resolves D (tiny LP residual)
    G = VB.T @ VB.conj()
    M = np.sqrt(D) @ sqrtm_inv(G)               # rows v -> M v
    VB = VB @ M.T
    assert np.allclose(VB.T @ VB.conj(), D, atol=1e-13)
    # Alice: tied frame (track-style) + tiny vector, fixed up to resolve D exactly
    rngA = np.random.default_rng(5)
    Om = F.random_isometry(3, 2, rngA)
    Y = np.array([np.sqrt(s[1]), np.sqrt(s[2])])[None, :] * Om.conj()
    rows_ = []
    for y in Y:
        ny = np.linalg.norm(y)
        rows_ += [np.concatenate([[ny], y]) / np.sqrt(2), np.concatenate([[ny], -y]) / np.sqrt(2)]
    VA0 = np.array(rows_, dtype=complex)
    eps2 = 1e-11
    e = np.sqrt(eps2 / 5) * np.concatenate([[1], u_e])  # |e|^2 = eps2, c(e) = 1/5
    VA1 = np.vstack([VA0, e])
    G = VA1.T @ VA1.conj()
    M = np.sqrt(D) @ sqrtm_inv(G)
    VA = VA1 @ M.T
    assert np.allclose(VA.T @ VA.conj(), D, atol=1e-13)
    e1 = np.array([1, 0, 0], dtype=complex)
    cA = F.overlaps_axis(VA, e1)
    cB = F.overlaps_axis(VB, e1)
    out = dict(s=list(s), cA=list(cA), cB_minus_half_max=float(np.abs(cB - 0.5).max()),
               alice_max_c_minus_half=float(cA.max() - 0.5))
    sel, kinds = F.select_triangle([VA, VB])
    x = VA[sel[0]] / np.linalg.norm(VA[sel[0]])
    y = VB[sel[1]] / np.linalg.norm(VB[sel[1]])
    out.update(impl_kinds=kinds, impl_sel=[int(k) for k in sel], impl_selected_cA=float(cA[sel[0]]),
               impl_inner=float(abs(np.vdot(x, y))))
    # exact construction: Alice is strict (max c > 1/2), select argmax c
    ka = int(np.argmax(cA))
    x2 = VA[ka] / np.linalg.norm(VA[ka])
    out.update(exact_rule_alice_index=ka, exact_rule_inner=float(abs(np.vdot(x2, y))),
               exact_rule_lemma_bound=float(np.sqrt(cA[ka] * cB[sel[1]]) -
                                            np.sqrt((1 - cA[ka]) * (1 - cB[sel[1]]))))
    # Born probabilities end-to-end via POVMs
    PA = [np.outer(a, a.conj()) for a in (VA / np.sqrt(s)[None, :]).conj()]
    PB = [np.outer(b, b.conj()) for b in (VB / np.sqrt(s)[None, :])]
    assert np.allclose(sum(PA), np.eye(3), atol=1e-10) and np.allclose(sum(PB), np.eye(3), atol=1e-10)
    out['impl_born'] = F.quantum_prob(s, PA[sel[0]], PB[sel[1]])
    out['exact_rule_born'] = F.quantum_prob(s, PA[ka], PB[sel[1]])
    print(json.dumps(out, indent=1, default=float))
    json.dump(out, open(os.path.join(HERE, 'results', 'edge_tolerance.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
