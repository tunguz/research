#!/usr/bin/env python3
"""Independent NUMERICAL re-check of claim C3 with different generators, seeds and Born-rule route.

Differences from the track's test_representation.py (which is NOT imported):
  * states: generic pure states Psi (3x3 coefficient matrix, Haar-random or with a
    prescribed spectrum and random local unitaries); the Schmidt form is obtained by
    numpy SVD, Psi = U diag(sv) Vh, so the reduction 'absorb local unitaries' is
    exercised too (alpha' = U^dag alpha, beta' = conj(Vh) beta);
  * Born rule computed on the ORIGINAL (non-Schmidt) 9-vector with kron(A, B);
    a second route uses the bilinear form sum_ij s_i s_j A'_ij B'_ij;
  * POVMs: E_k = S^{-1/2} X_k X_k^dag S^{-1/2} with X_k of rank 0..3 (full-rank
    effects included), plus projective bases from expm(iH);
  * rank-one refinements are NON-orthogonal and over-complete: columns of
    E^{1/2} W^dag with W a random k x 3 isometry, k = 3..5;
  * seeds differ from the track's.
Negative controls: no conjugation (Born fails, frame identity holds), conjugation on
both sides (fails), conjugation on Bob only (works), D = diag(s^2) (fails).
Writes results/numeric_check.json.
"""
import json
import os
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def herm_unitary(n, rng):
    X = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    H = (X + X.conj().T) / 2
    w, V = np.linalg.eigh(H)
    return (V * np.exp(1j * 3.0 * w)) @ V.conj().T


def isometry(k, d, rng):
    return herm_unitary(k, rng)[:, :d]


def psd_sqrt(E):
    w, V = np.linalg.eigh((E + E.conj().T) / 2)
    w = np.clip(w, 0, None)
    return (V * np.sqrt(w)) @ V.conj().T


def random_povm(rng):
    kind = rng.integers(3)
    if kind == 0:  # projective basis
        U = herm_unitary(3, rng)
        return [np.outer(U[:, k], U[:, k].conj()) for k in range(3)]
    n = int(rng.integers(2, 8))
    Ms = []
    for _ in range(n):
        r = int(rng.choice([0, 1, 1, 2, 3]))
        if r == 0:
            Ms.append(np.zeros((3, 3), complex))
        else:
            X = rng.normal(size=(3, r)) + 1j * rng.normal(size=(3, r))
            Ms.append(X @ X.conj().T)
    S = sum(Ms)
    if np.linalg.matrix_rank(S, tol=1e-9) < 3:
        Ms[0] = Ms[0] + np.eye(3)
        S = sum(Ms)
    w, V = np.linalg.eigh(S)
    Sm = (V / np.sqrt(w)) @ V.conj().T
    return [Sm @ M @ Sm for M in Ms]


def refine(E, rng):
    """Over-complete non-orthogonal rank-one refinement: E = sum_j r_j r_j^dag."""
    if np.abs(E).max() < 1e-15:
        return []
    k = int(rng.integers(3, 6))
    W = isometry(k, 3, rng)
    R = psd_sqrt(E) @ W.conj().T        # columns r_j; R R^dag = E^{1/2} W^dag W E^{1/2} = E
    return [R[:, j] for j in range(k)]


def random_state(rng, mode):
    if mode == 'haar':
        Psi = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    else:
        s = np.array(mode, float)
        Psi = herm_unitary(3, rng) @ np.diag(s) @ herm_unitary(3, rng).T
    return Psi / np.linalg.norm(Psi)


def main():
    t0 = time.time()
    rng = np.random.default_rng(424242017)
    modes = ['haar'] * 30 + [(1, 1, 1), (1, 1, 0), (1, 0.4, 0), (1, 0, 0), (2, 1, 1), (1, 1, 1e-4),
                             (1, 1e-4, 1e-4), (1, 0.5, 0.5), (1, 1 / 26, 1 / 26), (3, 2, 1),
                             (1, 1 - 1e-9, 1 - 2e-9), (1, 0.999, 0.001)]
    modes = modes * 3
    stat = dict(states=0, outcome_pairs=0, rank1_vector_pairs=0,
                max_frame_err=0.0, max_frame_err_noconj=0.0,
                max_born_err_route_kron=0.0, max_born_err_route_bilinear=0.0,
                max_err_conj_on_bob=0.0,
                max_err_noconj=0.0, frac_pairs_noconj_err_gt_1em6=0.0,
                max_err_both_conj=0.0, max_err_D_squares=0.0,
                zero_constructed=0, max_true_p_at_constructed_zero=0.0,
                min_noconj_p_at_constructed_zero=np.inf)
    n_noconj_bad = 0
    for mode in modes:
        Psi = random_state(rng, mode)
        psi = Psi.reshape(9)                      # index 3*i + j, Alice index i
        U, sv, Vh = np.linalg.svd(Psi)
        Ud, Vd = U.conj().T, Vh.conj()             # alpha' = U^dag alpha, beta' = conj(Vh) beta
        s = sv
        Dh = np.sqrt(s)
        D = np.diag(s)
        A = [random_povm(rng) for _ in range(3)]
        B = [random_povm(rng) for _ in range(3)]
        RA = [[refine(E, rng) for E in P] for P in A]
        RB = [[refine(E, rng) for E in Q] for Q in B]

        def frame(R, side, conj_on, metric):
            out = []
            for vecs in R:
                us = []
                for v in vecs:
                    vp = (Ud @ v) if side == 'A' else (Vd @ v)
                    if conj_on:
                        vp = vp.conj()
                    us.append(metric * vp)
                out.append(us)
            return out

        FA = [frame(R, 'A', True, Dh) for R in RA]
        FB = [frame(R, 'B', False, Dh) for R in RB]
        FAw = [frame(R, 'A', False, Dh) for R in RA]
        FBc = [frame(R, 'B', True, Dh) for R in RB]
        FA2 = [frame(R, 'A', True, s) for R in RA]       # D = diag(s^2) split symmetrically
        FB2 = [frame(R, 'B', False, s) for R in RB]
        for F in FA + FB:
            M = sum((np.outer(u, u.conj()) for us in F for u in us), np.zeros((3, 3), complex))
            stat['max_frame_err'] = max(stat['max_frame_err'], np.abs(M - D).max())
        for F in FAw:
            M = sum((np.outer(u, u.conj()) for us in F for u in us), np.zeros((3, 3), complex))
            stat['max_frame_err_noconj'] = max(stat['max_frame_err_noconj'], np.abs(M - D).max())
        for x, P in enumerate(A):
            for y, Q in enumerate(B):
                for a, EA in enumerate(P):
                    EAp = Ud @ EA @ Ud.conj().T
                    for b, EB in enumerate(Q):
                        EBp = Vd @ EB @ Vd.conj().T
                        p_kron = float(np.real(psi.conj() @ np.kron(EA, EB) @ psi))
                        p_bil = float(np.real(np.sum(np.outer(s, s) * EAp * EBp)))

                        def fsum(FAx, FBy):
                            return float(sum(abs(np.vdot(ub, ua)) ** 2 for ua in FAx[a] for ub in FBy[b]))
                        pf = fsum(FA[x], FB[y])
                        stat['outcome_pairs'] += 1
                        stat['rank1_vector_pairs'] += len(FA[x][a]) * len(FB[y][b])
                        stat['max_born_err_route_kron'] = max(stat['max_born_err_route_kron'], abs(p_kron - pf))
                        stat['max_born_err_route_bilinear'] = max(stat['max_born_err_route_bilinear'], abs(p_bil - pf))
                        e_bob = abs(fsum(FAw[x], FBc[y]) - p_kron)
                        stat['max_err_conj_on_bob'] = max(stat['max_err_conj_on_bob'], e_bob)
                        e_w = abs(fsum(FAw[x], FB[y]) - p_kron)
                        stat['max_err_noconj'] = max(stat['max_err_noconj'], e_w)
                        n_noconj_bad += e_w > 1e-6
                        stat['max_err_both_conj'] = max(stat['max_err_both_conj'], abs(fsum(FA[x], FBc[y]) - p_kron))
                        stat['max_err_D_squares'] = max(stat['max_err_D_squares'], abs(fsum(FA2[x], FB2[y]) - p_kron))
        # constructed zeros (full Schmidt rank only): Bob vector with u_B perpendicular to u_A
        if s[2] > 1e-6:
            for x in range(3):
                for a in range(len(A[x])):
                    for k, ua in enumerate(FA[x][a]):
                        if np.linalg.norm(ua) < 1e-9:
                            continue
                        c = rng.normal(size=3) + 1j * rng.normal(size=3)
                        w = np.cross(ua.conj(), c)          # w^dag ua = 0
                        bp = w / Dh
                        beta = Vh.T @ bp                    # physical Bob vector (V = Vh^T)
                        beta /= np.linalg.norm(beta)
                        alpha = RA[x][a][k]
                        amp = np.kron(alpha, beta).conj() @ psi
                        p_true = abs(amp) ** 2
                        uaw = FAw[x][a][k]
                        ubw = Dh * (Vd @ beta)
                        p_w = abs(np.vdot(ubw, uaw)) ** 2 / (np.linalg.norm(ubw) ** 2 * np.linalg.norm(uaw) ** 2)
                        stat['zero_constructed'] += 1
                        stat['max_true_p_at_constructed_zero'] = max(stat['max_true_p_at_constructed_zero'], p_true)
                        stat['min_noconj_p_at_constructed_zero'] = min(stat['min_noconj_p_at_constructed_zero'], p_w)
        stat['states'] += 1
    stat['frac_pairs_noconj_err_gt_1em6'] = n_noconj_bad / stat['outcome_pairs']
    # Real POVMs: conjugation irrelevant (sanity) -- real state, real refinements
    max_real = 0.0
    for _ in range(200):
        s = np.sort(rng.random(3))[::-1]
        s /= np.linalg.norm(s)
        Qa = np.linalg.qr(rng.normal(size=(3, 3)))[0]
        Qb = np.linalg.qr(rng.normal(size=(3, 3)))[0]
        for i in range(3):
            for j in range(3):
                al, be = Qa[:, i], Qb[:, j]
                p_true = float(np.sum(s * al * be) ** 2)
                p_w = float(np.dot(np.sqrt(s) * be, np.sqrt(s) * al) ** 2)
                max_real = max(max_real, abs(p_true - p_w))
    stat['real_vectors_noconj_max_err'] = max_real
    stat['seconds'] = time.time() - t0
    out = {k: (float(v) if isinstance(v, (np.floating, float)) else v) for k, v in stat.items()}
    print(json.dumps(out, indent=1))
    ok = (out['max_frame_err'] < 1e-12 and out['max_frame_err_noconj'] < 1e-12 and
          out['max_born_err_route_kron'] < 1e-12 and out['max_born_err_route_bilinear'] < 1e-12 and
          out['max_err_conj_on_bob'] < 1e-12 and out['max_err_noconj'] > 1e-2 and
          out['max_err_both_conj'] > 1e-2 and out['max_err_D_squares'] > 1e-2 and
          out['max_true_p_at_constructed_zero'] < 1e-20 and out['min_noconj_p_at_constructed_zero'] > 0 and
          out['real_vectors_noconj_max_err'] < 1e-12)
    out['all_expected_outcomes'] = bool(ok)
    with open(os.path.join(HERE, 'results', 'numeric_check.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print('ALL EXPECTED OUTCOMES:', ok)
    assert ok


if __name__ == '__main__':
    main()
