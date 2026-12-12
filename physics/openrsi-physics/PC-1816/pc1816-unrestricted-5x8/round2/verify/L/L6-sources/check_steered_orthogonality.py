"""L6 side check (numerical, tiny): scope of the BPQS -> bipartite-KS step.

Cabello PRL 134, 010201 (arXiv:2311.17735v3) Thm 1 and Trandafir-Cabello (arXiv:2410.17470v2)
Thm 1 sketch build Bob's B-KS elements from Alice's conditional states after Bob's projective
outcome, rho_b ~ Tr_B[(1 x Q_b)|psi><psi|(1 x Q_b)], and use that, for fixed y, these are
mutually orthogonal and sum to the identity.  In the Schmidt basis rho_b ~ S Q_b^T S with
S = diag(s).  The supports are mutually orthogonal for every Bob basis iff S is proportional
to I (maximally entangled).  This script shows the overlap is nonzero for a generic Bob basis
and a non-maximal state, and zero at Phi_3.
"""
import json
import sys
import numpy as np

rng = np.random.default_rng(20261207)


def haar_unitary(d):
    z = (rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / abs(np.diag(r)))


def max_offdiag_overlap(s, U):
    S = np.diag(s)
    rhos = []
    for b in range(3):
        v = U[:, b:b + 1]
        Q = v @ v.conj().T
        rhos.append(S @ Q.T @ S)
    m = 0.0
    for i in range(3):
        for j in range(i + 1, 3):
            m = max(m, abs(np.trace(rhos[i] @ rhos[j])))
    tot = sum(rhos)
    return m, float(np.linalg.norm(tot - np.eye(3) * np.trace(tot) / 3))


out = {}
U = haar_unitary(3)
for name, s in [('Phi_3', np.ones(3) / np.sqrt(3)),
                ('nonmax_s=(0.62,0.57,0.54)', np.array([0.62, 0.57, 0.54]))]:
    s = s / np.linalg.norm(s)
    m, dev = max_offdiag_overlap(s, U)
    out[name] = {'max_HS_overlap_between_distinct_steered_states': m,
                 'distance_of_sum_from_multiple_of_identity': dev}
print(json.dumps(out, indent=1))
with open(sys.argv[1] if len(sys.argv) > 1 else 'steered_orthogonality.json', 'w') as f:
    json.dump(out, f, indent=1)
