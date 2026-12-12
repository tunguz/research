#!/usr/bin/env python3
"""NUMERICAL stress test for the general half of claim C8, written independently of
the track (different frame generator, different seeds, direct Born-rule check).

Generator: tied frames are built by LP (scipy HiGHS) weights w_k >= 0 on random
transverse unit vectors u_k in C^2 subject to
    sum w_k = s1,  sum w_k u_k = 0,  sum w_k u_k u_k^dag = diag(s2, s3),
so v_k = sqrt(w_k) (1, u_k) resolves D = diag(s2+s3, s2, s3) and every v_k has exactly
half its squared norm on e1.  These frames are generally NOT made of antipodal pairs
(unlike the track's generator); a 'symmetrised' variant (w/2 at u and at -u) is mixed in
to create the antipodal structure a naive rule trips over.  Generic (non-tied) frames
come from random rank-one POVMs filtered by D^(1/2).

Per trial: |X| Alice inputs and |Y| Bob inputs, each using a randomly permuted,
randomly re-phased copy of a frame from a small pool (so copies recur across parties).
Rules compared:
  naive     : first index attaining max c (c = |v1|^2/|v|^2, tolerance 1e-9)
  proof rule: strict-majority vector where max c > 1/2; in tied frames a random vector
              with f(u) > 0 for one random real-linear f on C^2 = R^4 shared by all inputs.
Metric: min over Alice/Bob input pairs of the normalised |u_B^dag u_A|; for s3 > 0 also
the direct Born probability <psi| A (x) B |psi> (explicit 9x9 Kronecker products).
Writes results/c8_numeric.json.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
TOL_TIE = 1e-9
STATS = {'born_vs_filtered_maxabs': 0.0, 'born_min_normalised': float('inf')}


def rand_unit_c2(rng, n):
    Z = rng.normal(size=(n, 2)) + 1j * rng.normal(size=(n, 2))
    return Z / np.linalg.norm(Z, axis=1, keepdims=True)


def lp_tied_frame(s2, s3, rng, n_cand=24, tries=40):
    for _ in range(tries):
        U = rand_unit_c2(rng, n_cand)
        if s3 == 0.0:
            U[:, 1] = 0.0
            U[:, 0] = U[:, 0] / np.abs(U[:, 0])
        rows = [U[:, 0].real, U[:, 0].imag, U[:, 1].real, U[:, 1].imag,
                np.abs(U[:, 0]) ** 2, np.abs(U[:, 1]) ** 2,
                (U[:, 0] * U[:, 1].conj()).real, (U[:, 0] * U[:, 1].conj()).imag]
        Aeq = np.array(rows)
        beq = np.array([0, 0, 0, 0, s2, s3, 0, 0], dtype=float)
        r = linprog(rng.random(n_cand), A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * n_cand,
                    method='highs')
        if r.status != 0:
            continue
        keep = r.x > 1e-11
        V = np.sqrt(r.x[keep])[:, None] * np.concatenate(
            [np.ones((keep.sum(), 1)), U[keep]], axis=1)
        if np.allclose(V.T @ V.conj(), np.diag([s2 + s3, s2, s3]), atol=1e-9):
            return V.astype(complex)
    return None


def symmetrise(V):
    W = []
    for v in V:
        W.append(v / np.sqrt(2))
        W.append(np.concatenate([[v[0]], -v[1:]]) / np.sqrt(2))
    return np.array(W)


def generic_frame(s, K, rng):
    Z = rng.normal(size=(K, 3)) + 1j * rng.normal(size=(K, 3))
    Q, _ = np.linalg.qr(Z)               # K x 3, orthonormal columns
    V = np.sqrt(s)[None, :] * Q          # rows D^(1/2) q_k ; sum v v^dag = D
    return V


def c_vals(V):
    n2 = np.sum(np.abs(V) ** 2, axis=1)
    return np.abs(V[:, 0]) ** 2 / n2


def naive_rule(V):
    c = c_vals(V)
    return int(np.flatnonzero(c >= c.max() - TOL_TIE)[0])


def proof_rule(frames, rng):
    f = rng.normal(size=4)
    sel, kinds = [], []
    for V in frames:
        c = c_vals(V)
        k = int(np.argmax(c))
        if c[k] > 0.5 + TOL_TIE:
            sel.append(k)
            kinds.append('strict')
            continue
        assert c[k] >= 0.5 - TOL_TIE, 'tie-case frame with max c < 1/2 ?'
        U = V[:, 1:] / V[:, :1]
        fu = f[0] * U[:, 0].real + f[1] * U[:, 0].imag + f[2] * U[:, 1].real + f[3] * U[:, 1].imag
        assert np.min(np.abs(fu)) > 1e-9, 'functional not admissible'
        elig = np.flatnonzero(fu > 0)
        assert elig.size > 0, 'mean-zero argument violated'
        sel.append(int(rng.choice(elig)))
        kinds.append('tied')
    return sel, kinds


def cross_min(FA, FB, SA, SB):
    best = np.inf
    for VA, a in zip(FA, SA):
        ua = VA[a] / np.linalg.norm(VA[a])
        for VB, b in zip(FB, SB):
            ub = VB[b] / np.linalg.norm(VB[b])
            best = min(best, abs(np.vdot(ub, ua)))
    return best


def born_min(s, FA, FB, SA, SB):
    """direct <psi|A(x)B|psi> for the selected outcomes; frames -> POVM vectors."""
    sn = s / np.linalg.norm(s)
    scale = np.sqrt(np.sum(s ** 2)) ** 0.5   # frames resolve diag(s); rescale to diag(sn)
    psi = np.zeros(9, dtype=complex)
    for i in range(3):
        psi[4 * i] = sn[i]
    best = np.inf
    for VA, a in zip(FA, SA):
        alpha = ((VA[a] / scale) / np.sqrt(sn)).conj()
        A = np.outer(alpha, alpha.conj())
        for VB, b in zip(FB, SB):
            beta = (VB[b] / scale) / np.sqrt(sn)
            B = np.outer(beta, beta.conj())
            pr = float(np.real(np.vdot(psi, np.kron(A, B) @ psi)))
            ua, ub = VA[a] / scale, VB[b] / scale
            ov2 = abs(np.vdot(ub, ua)) ** 2
            STATS['born_vs_filtered_maxabs'] = max(STATS['born_vs_filtered_maxabs'], abs(pr - ov2))
            STATS['born_min_normalised'] = min(STATS['born_min_normalised'],
                                               pr / (np.vdot(ua, ua).real * np.vdot(ub, ub).real))
            best = min(best, pr)
    return best


def check_povm(s, V):
    sn = s / np.linalg.norm(s)
    scale = np.sqrt(np.sum(s ** 2)) ** 0.5
    al = (V / scale) / np.sqrt(sn)[None, :]
    return np.allclose(al.T @ al.conj(), np.eye(3), atol=1e-8)


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 91_1206
    n_trials = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    rng = np.random.default_rng(seed)
    t0 = time.time()
    st = dict(trials=0, naive_fail=0, proof_fail=0, born_checked=0, born_fail=0,
              proof_min_cross=np.inf, proof_min_born=np.inf, tied_inputs=0, strict_inputs=0,
              lp_frames=0, sym_frames=0, generic_frames=0, s3_zero_trials=0, s2_eq_s3_trials=0,
              povm_ok=True)
    while st['trials'] < n_trials:
        it = st['trials']
        s2, s3 = sorted(rng.random(2), reverse=True)
        if it % 10 == 0:
            s3 = 0.0
        elif it % 10 == 1:
            s3 = s2
        s = np.array([s2 + s3, s2, s3])
        pool = []
        for _ in range(int(rng.integers(1, 4))):
            V = lp_tied_frame(s2, s3, rng)
            if V is None:
                continue
            if rng.random() < 0.5:
                pool.append(symmetrise(V))
                st['sym_frames'] += 1
            else:
                pool.append(V)
                st['lp_frames'] += 1
        if not pool:
            continue
        if s3 > 0 and rng.random() < 0.5:
            pool.append(generic_frame(s, int(rng.integers(3, 7)), rng))
            st['generic_frames'] += 1
        mA, mB = int(rng.integers(1, 9)), int(rng.integers(1, 9))

        def draw():
            V = pool[int(rng.integers(len(pool)))]
            V = V[rng.permutation(V.shape[0])]
            return V * np.exp(2j * np.pi * rng.random(V.shape[0]))[:, None]

        FA = [draw() for _ in range(mA)]
        FB = [draw() for _ in range(mB)]
        nA = [naive_rule(V) for V in FA]
        nB = [naive_rule(V) for V in FB]
        if cross_min(FA, FB, nA, nB) < 1e-9:
            st['naive_fail'] += 1
        sel, kinds = proof_rule(FA + FB, rng)
        SA, SB = sel[:mA], sel[mA:]
        st['tied_inputs'] += kinds.count('tied')
        st['strict_inputs'] += kinds.count('strict')
        cm = cross_min(FA, FB, SA, SB)
        st['proof_min_cross'] = min(st['proof_min_cross'], cm)
        if cm < 1e-9:
            st['proof_fail'] += 1
        if s3 > 0:
            st['povm_ok'] &= all(check_povm(s, V) for V in FA + FB)
            bm = born_min(s, FA, FB, SA, SB)
            st['born_checked'] += 1
            st['proof_min_born'] = min(st['proof_min_born'], bm)
            if bm < 1e-12:
                st['born_fail'] += 1
        else:
            st['s3_zero_trials'] += 1
        if s3 == s2:
            st['s2_eq_s3_trials'] += 1
        st['trials'] += 1
    st.update(STATS)
    st['seed'] = seed
    st['seconds'] = round(time.time() - t0, 2)
    st = {k: (float(v) if isinstance(v, (np.floating, float)) else v) for k, v in st.items()}
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    out = os.path.join(HERE, 'results', 'c8_numeric_seed%d.json' % seed)
    with open(out, 'w') as fh:
        json.dump(st, fh, indent=1)
    print(json.dumps(st, indent=1))


if __name__ == '__main__':
    main()
