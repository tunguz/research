#!/usr/bin/env python3
"""Caveat check (numerical): the representation needs a JOINT Schmidt decomposition
psi = sum_i s_i e_i (x) f_i with s_i >= 0.  Taking Alice's and Bob's bases as independent
eigenbases of rho_A, rho_B (arbitrary phases / rotations in degenerate eigenspaces) breaks
p = |u_B^dag u_A|^2.  This is an implementation pitfall, not a defect of the claim (which is
stated in Schmidt coordinates).  Writes results/pitfall_independent_eigenbases.json."""
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))

def haar(n, rng):
    Z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))

def main():
    rng = np.random.default_rng(7)
    out = {}
    for name, s in [('nondegenerate', [0.8, 0.5, 0.3]), ('degenerate', [1, 1, 0.3])]:
        s = np.array(s) / np.linalg.norm(s)
        errs_joint, errs_indep = [], []
        for _ in range(200):
            UA, UB = haar(3, rng), haar(3, rng)
            M = UA @ np.diag(s) @ UB.T
            psi = M.reshape(9)
            U, S, Wh = np.linalg.svd(M)
            BobS = Wh.T                      # conj(W) = (W^dag)^T
            rhoA = M @ M.conj().T            # Alice reduced state
            rhoB = M.T @ M.conj()            # Bob reduced state
            wa, EA = np.linalg.eigh(rhoA); EA = EA[:, ::-1] * np.exp(1j * rng.uniform(0, 6.3, 3))
            wb, EB = np.linalg.eigh(rhoB); EB = EB[:, ::-1] * np.exp(1j * rng.uniform(0, 6.3, 3))
            Dh_ind = np.sqrt(np.sqrt(np.clip(wa[::-1], 0, None)))
            a = rng.normal(size=3) + 1j * rng.normal(size=3)
            b = rng.normal(size=3) + 1j * rng.normal(size=3)
            p = abs(np.vdot(np.kron(a, b), psi)) ** 2
            uA = np.sqrt(S) * (U.conj().T @ a).conj(); uB = np.sqrt(S) * (BobS.conj().T @ b)
            errs_joint.append(abs(p - abs(np.vdot(uB, uA)) ** 2))
            uA2 = Dh_ind * (EA.conj().T @ a).conj(); uB2 = Dh_ind * (EB.conj().T @ b)
            errs_indep.append(abs(p - abs(np.vdot(uB2, uA2)) ** 2))
        out[name] = dict(max_err_joint_svd=float(max(errs_joint)), max_err_independent_eigenbases=float(max(errs_indep)))
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(HERE, 'results', 'pitfall_independent_eigenbases.json'), 'w'), indent=1)

if __name__ == '__main__':
    main()
