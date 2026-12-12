#!/usr/bin/env python3
"""Adversarial NUMERICAL stress test of claim C3 beyond the track's test.

Differences from the track's test_representation.py:
  * GENERAL states: coefficient matrix M = U_A diag(s) U_B^T with Haar local unitaries,
    Schmidt decomposition recovered by numpy SVD (M = U S W^dag; Alice Schmidt vectors
    U[:,i], Bob Schmidt vectors conj(W)[:,i]); POVMs are given in the computational basis.
  * Extreme spectra: product (1,0,0), rank 2, exact degeneracies, s3 down to 1e-16,
    near-ties s1 = s2 + s3.
  * POVMs with 1..40 outcomes, effect ranks 0..3 (incl. identity effect), tiny effects
    (eigenvalues ~1e-9), effects aligned with Schmidt vectors, and Bob bases containing
    an exact zero against a chosen Alice piece.
  * Variants: claimed / conj on Bob only / no conj / conj both / D = diag(s^2) /
    wrong Bob Schmidt basis (W instead of conj(W)) -- the last is an implementation pitfall.
Reports max absolute error vs the full 9x9 Born rule, max frame-resolution error, and
zero-pattern agreement on constructed zeros.  Fixed seed.  Writes results/stress_numeric.json.
"""
import json
import os
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def haar(n, rng):
    Z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))


def random_povm(rng, n_out, max_rank=3, zero_prob=0.1, tiny_prob=0.1):
    """Random POVM: random isometry rows grouped into effects; optional tiny effects."""
    ranks = [0 if rng.random() < zero_prob else int(rng.integers(1, max_rank + 1)) for _ in range(n_out)]
    if sum(ranks) < 3:
        ranks[0] += 3 - sum(ranks)
    K = sum(ranks)
    Zm = rng.normal(size=(K, 3)) + 1j * rng.normal(size=(K, 3))
    if rng.random() < tiny_prob and K > 3:
        Zm[-1] *= 1e-9         # one nearly-zero rank-one piece (after orthonormalisation it is tiny)
    # make rows of W (K x 3) satisfy W^dag W = I via inverse square root of Zm^dag Zm
    S = Zm.conj().T @ Zm
    w, V = np.linalg.eigh(S)
    W = Zm @ (V @ np.diag(w ** -0.5) @ V.conj().T)
    effects, row = [], 0
    for r in ranks:
        E = np.zeros((3, 3), complex)
        for _ in range(r):
            a = W[row].conj()
            E += np.outer(a, a.conj())
            row += 1
        effects.append(E)
    assert np.allclose(sum(effects), np.eye(3), atol=1e-10)
    return effects


def refine(E, tol=1e-15):
    w, V = np.linalg.eigh((E + E.conj().T) / 2)
    return [np.sqrt(w[k]) * V[:, k] for k in range(3) if w[k] > tol]


def main():
    rng = np.random.default_rng(18160003)
    spectra = []
    fixed = [[1, 0, 0], [1, 1, 0], [1, 0.3, 0], [1, 1, 1], [2, 1, 1], [1, 0.5, 0.5],
             [1, 1, 1e-6], [1, 1, 1e-12], [1, 1, 1e-16], [1, 1e-8, 1e-8], [1, 0.6, 0.4 + 1e-12],
             [1, 1e-16, 0], [1, 1 - 1e-12, 1e-3]]
    for f in fixed:
        spectra.append(np.array(f, float))
    for _ in range(120):
        spectra.append(rng.random(3) ** rng.uniform(0.5, 6))
    variants = ['claimed', 'conj_bob_only', 'no_conj', 'conj_both', 'D_s2', 'wrong_bob_basis']
    max_err = {v: 0.0 for v in variants}
    max_frame_err = 0.0
    max_frame_err_noconj = 0.0
    n_pairs = 0
    zero_tests = 0
    zero_fail_claimed = 0
    zero_detect_noconj = 0
    max_zero_born = max_zero_frame = 0.0
    max_rel_err = 0.0
    t0 = time.time()
    for s in spectra:
        s = np.sort(s)[::-1]
        s = s / np.linalg.norm(s)
        for rep in range(4):
            UA, UB = haar(3, rng), haar(3, rng)
            M = UA @ np.diag(s) @ UB.T
            psi = M.reshape(9)               # index 3j + k
            U, S, Wh = np.linalg.svd(M)
            W = Wh.conj().T                  # M = U S W^dag
            BobS = W.conj()                  # Bob Schmidt vectors: columns of conj(W)
            # sanity: M = sum_i S_i U[:,i] (x) BobS[:,i]
            assert np.allclose(M, sum(S[i] * np.outer(U[:, i], BobS[:, i]) for i in range(3)), atol=1e-12)
            Dh = np.sqrt(S)
            nA, nB = int(rng.integers(1, 4)), int(rng.integers(1, 4))
            A = [random_povm(rng, int(rng.integers(1, 41))) for _ in range(nA)]
            Bp = [random_povm(rng, int(rng.integers(1, 41))) for _ in range(nB)]
            # Bob basis with an exact zero against a chosen Alice piece (built in Schmidt coords)
            pieceA = refine(A[0][int(np.argmax([np.trace(E).real for E in A[0]]))])[0]
            aS = U.conj().T @ pieceA
            wv = S * aS.conj()                # D conj(alpha_S)
            if np.linalg.norm(wv) > 1e-8:
                z = rng.normal(size=3) + 1j * rng.normal(size=3)
                b1 = z - (np.vdot(wv, z) / np.vdot(wv, wv)) * wv
                Qm, _ = np.linalg.qr(np.stack([b1, rng.normal(size=3) + 1j * rng.normal(size=3),
                                               rng.normal(size=3) + 1j * rng.normal(size=3)], axis=1))
                # Schmidt coords -> computational: beta = BobS beta_S
                Bz = [np.outer(BobS @ Qm[:, k], (BobS @ Qm[:, k]).conj()) for k in range(3)]
                assert np.allclose(sum(Bz), np.eye(3), atol=1e-12)
                Bp.append(Bz)
                zpair = (0, len(Bp) - 1, int(np.argmax([np.trace(E).real for E in A[0]])), 0)
            else:
                zpair = None

            def frame(P, party, v):
                out = []
                for lab, E in enumerate(P):
                    for a in refine(E):
                        if party == 'A':
                            vs = U.conj().T @ a
                        else:
                            vs = (W.conj().T @ a) if v == 'wrong_bob_basis' else (BobS.conj().T @ a)
                        cj = {'claimed': party == 'A', 'conj_bob_only': party == 'B', 'no_conj': False,
                              'conj_both': True, 'D_s2': party == 'A', 'wrong_bob_basis': party == 'A'}[v]
                        dd = S if v == 'D_s2' else Dh
                        out.append((lab, dd * (vs.conj() if cj else vs)))
                return out

            FR = {(v, p, i): frame(P, p, v) for v in variants for p, L in (('A', A), ('B', Bp))
                  for i, P in enumerate(L)}
            for p, L in (('A', A), ('B', Bp)):
                for i, P in enumerate(L):
                    V = np.array([u for _, u in FR[('claimed', p, i)]])
                    max_frame_err = max(max_frame_err, np.abs(V.T @ V.conj() - np.diag(S)).max())
                    V2 = np.array([u for _, u in FR[('no_conj', p, i)]])
                    max_frame_err_noconj = max(max_frame_err_noconj, np.abs(V2.T @ V2.conj() - np.diag(S)).max())
            def arr(fr, n):
                labs = np.array([l for l, _ in fr], int)
                V = np.array([u for _, u in fr]).reshape(len(fr), 3)
                I = np.zeros((len(fr), n))
                I[np.arange(len(fr)), labs] = 1.0
                return V, I

            for x, P in enumerate(A):
                for y, Q in enumerate(Bp):
                    PB = np.array([[float(np.real(psi.conj() @ np.kron(EA, EB) @ psi)) for EB in Q] for EA in P])
                    n_pairs += PB.size
                    for v in variants:
                        VA, IA = arr(FR[(v, 'A', x)], len(P))
                        VB, IB = arr(FR[(v, 'B', y)], len(Q))
                        Gm = np.abs(VB.conj() @ VA.T) ** 2          # (nPb, nPa)
                        PF = IA.T @ Gm.T @ IB                        # (nA, nB)
                        max_err[v] = max(max_err[v], float(np.abs(PB - PF).max()))
                        if v == 'claimed':
                            mask = PB > 1e-6
                            if mask.any():
                                max_rel_err = max(max_rel_err, float((np.abs(PB - PF)[mask] / PB[mask]).max()))
                    if zpair is not None and (x, y) == zpair[:2]:
                        zero_tests += 1
                        beta = BobS @ Qm[:, 0]
                        ua = Dh * (U.conj().T @ pieceA).conj()
                        ub = Dh * (BobS.conj().T @ beta)
                        ipf = abs(np.vdot(ub, ua)) ** 2
                        ipb = abs(np.vdot(np.kron(pieceA, beta), psi)) ** 2
                        max_zero_born = max(max_zero_born, ipb)
                        max_zero_frame = max(max_zero_frame, ipf)
                        zero_fail_claimed += (ipf > 1e-20)
                        ua_w = Dh * (U.conj().T @ pieceA)
                        zero_detect_noconj += (abs(np.vdot(ub, ua_w)) ** 2 > 1e-8)
    out = dict(spectra=len(spectra), states=len(spectra) * 4, outcome_pairs=n_pairs,
               max_abs_error=max_err, max_rel_error_claimed_p_gt_1em6=max_rel_err,
               max_frame_resolution_error_claimed=max_frame_err,
               max_frame_resolution_error_no_conj=max_frame_err_noconj,
               constructed_zero_tests=zero_tests, max_born_value_at_constructed_zero=max_zero_born,
               max_frame_value_at_constructed_zero=max_zero_frame,
               constructed_zeros_missed_by_claimed=zero_fail_claimed,
               constructed_zeros_destroyed_by_no_conj=zero_detect_noconj,
               seconds=time.time() - t0)
    print(json.dumps(out, indent=1, default=lambda o: o.item()))
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, "results", "stress_numeric.json"), "w"), indent=1, default=lambda o: o.item())
    assert max_err['claimed'] < 1e-12 and max_err['conj_bob_only'] < 1e-12
    assert max_frame_err < 1e-12 and max_frame_err_noconj < 1e-12
    assert zero_fail_claimed == 0


if __name__ == '__main__':
    main()
