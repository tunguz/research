#!/usr/bin/env python3
"""Check the common-frame representation numerically against the Born rule.

For random pure two-qutrit states (incl. Schmidt rank 2 and degenerate spectra)
and random POVMs with rank-1/rank-2/zero effects:
  (a) every filtered frame resolves D = diag(s)       (Alice: u = D^1/2 conj(alpha); Bob: u = D^1/2 beta)
  (b) p(a,b|x,y) = <psi|A_a (x) B_b|psi> equals sum_{k in a, l in b} |u_B,l^dag u_A,k|^2
  (c) a WRONG variant (no conjugation on Alice) fails for complex POVMs (negative control)
  (d) the Bloch identity |c^dag w|^2 = (p + n.(p h))/2 used in the hemisphere proof.
Writes results/representation.json.
"""
import json
import os
import numpy as np
import frames as F

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    rng = np.random.default_rng(20261206)
    spectra = [F.normalize_s(rng.random(3)) for _ in range(40)]
    spectra += [F.normalize_s([1, 1, 0]), F.normalize_s([1, 0.3, 0]), F.normalize_s([1, 1, 1]),
                F.normalize_s([2, 1, 1]), F.normalize_s([1, 1, 1e-3]), F.normalize_s([1, 1e-3, 1e-3])]
    max_frame_err = max_prob_err = 0.0
    wrong_max = 0.0
    n_pairs = 0
    for s in spectra:
        D = np.diag(s)
        A = [F.random_povm(int(rng.integers(2, 7)), rng, max_rank=2, zero_prob=0.1) for _ in range(3)]
        B = [F.random_povm(int(rng.integers(2, 7)), rng, max_rank=2, zero_prob=0.1) for _ in range(3)]
        assert all(F.povm_ok(P) for P in A + B)
        FA = [F.filtered_frame(P, s, 'A') for P in A]
        FB = [F.filtered_frame(P, s, 'B') for P in B]
        for labs, V in FA + FB:
            max_frame_err = max(max_frame_err, np.abs(V.T @ V.conj() - D).max())
        for x, P in enumerate(A):
            la, VA = FA[x]
            # wrong variant: no conjugation on Alice's side
            VA_wrong = np.array([np.sqrt(s) * a for lab, a in F.refine(P)
                                 if np.linalg.norm(np.sqrt(s) * a) > F.EPS_ZERO])
            for y, Q in enumerate(B):
                lb, VB = FB[y]
                G = np.abs(VB.conj() @ VA.T) ** 2       # |u_B^dag u_A|^2, shape (nB, nA)
                Gw = np.abs(VB.conj() @ VA_wrong.T) ** 2
                for a, EA in enumerate(P):
                    for b, EB in enumerate(Q):
                        p = F.quantum_prob(s, EA, EB)
                        ia = [k for k, l in enumerate(la) if l == a]
                        ib = [k for k, l in enumerate(lb) if l == b]
                        pf = float(G[np.ix_(ib, ia)].sum()) if ia and ib else 0.0
                        pw = float(Gw[np.ix_(ib, ia)].sum()) if ia and ib else 0.0
                        max_prob_err = max(max_prob_err, abs(p - pf))
                        wrong_max = max(wrong_max, abs(p - pw))
                        n_pairs += 1
    # (d) Bloch identity
    bloch_err = 0.0
    for _ in range(2000):
        w = rng.normal(size=2) + 1j * rng.normal(size=2)
        n = rng.normal(size=3)
        n /= np.linalg.norm(n)
        c = F.qubit_ray(n)
        p, ph, q = F.bloch_data(np.array([[w[0], w[1], 0]]))
        lhs = abs(np.vdot(c, w)) ** 2
        rhs = (p[0] + n @ ph[0]) / 2
        bloch_err = max(bloch_err, abs(lhs - rhs))
    out = dict(spectra=len(spectra), outcome_pairs_checked=n_pairs,
               max_frame_resolution_error=max_frame_err,
               max_probability_error=max_prob_err,
               negative_control_max_error_without_conjugation=wrong_max,
               max_bloch_identity_error=bloch_err)
    print(json.dumps(out, indent=1))
    assert max_frame_err < 1e-10 and max_prob_err < 1e-12 and bloch_err < 1e-12
    assert wrong_max > 1e-3, "negative control should fail"
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'representation.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
