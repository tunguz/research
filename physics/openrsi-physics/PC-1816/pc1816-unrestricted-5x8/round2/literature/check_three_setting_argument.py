"""Sanity checks for the three-setting obstruction in local dimension <= 3
(D. Titov, physics-commons-research @71702b5bd55a, pc-1816/proof.md, Sections 1-3;
compare Zambrini Cruzeiro & Cabello, arXiv:2611.36617, Theorem 1 and App. C.3).

Qualitative chain checked here (track L, round 2):
 (a) If three unit vectors v1,v2,v3 are antidistinguishable by a POVM {E1,E2,E3}
     (E_i v_i = 0), the dilation u_i = (E_k^{1/2} v_i)_k has an empty block i, so the
     matrix C0 = [[1,-r12,-r13],[-r12,1,-r23],[-r13,-r23,1]] (r_ij = |<v_i,v_j>|) is a sum
     of three 2x2 PSD Gram blocks, hence PSD. det C0 = -d with
     d = r12^2 + r23^2 + r13^2 + 2 r12 r23 r13 - 1. So d > 0 => not antidistinguishable.
     [check 1: symbolic determinant identity; check 2: numerical PSD decomposition on
      random antidistinguishable triples built from a random 3-outcome POVM]
 (b) Draw one rank-one component from each of three ensembles of the same density
     matrix rho (weights p_i(t)). Then E[sum r_ij^2] = 3 tr rho^2 and
     E[r12 r23 r13] >= tr rho^3, so E[d] >= 3 tr rho^2 + 2 tr rho^3 - 1 >= 2/9 when
     rank(rho) <= 3.  [check 3: exact finite sums on random ensembles]
Standalone: numpy and sympy only. Not a proof; a consistency check of the cited argument.
"""
import numpy as np
import sympy as sp


def check_det_identity():
    r12, r13, r23 = sp.symbols('r12 r13 r23', real=True)
    C0 = sp.Matrix([[1, -r12, -r13], [-r12, 1, -r23], [-r13, -r23, 1]])
    d = r12**2 + r23**2 + r13**2 + 2 * r12 * r23 * r13 - 1
    assert sp.expand(C0.det() + d) == 0
    return True


def rand_unit(n, rng):
    v = rng.normal(size=n) + 1j * rng.normal(size=n)
    return v / np.linalg.norm(v)


def psd_sqrt(M):
    w, U = np.linalg.eigh(M)
    w = np.clip(w, 0, None)
    return (U * np.sqrt(w)) @ U.conj().T


def check_psd_decomposition(trials, rng):
    """Random POVM {E1,E2,E3} on C^3 with E_i rank-deficient; pick v_i in ker E_i.
    Verify C0 is PSD (min eigenvalue >= -1e-12) and d <= 1e-12."""
    worst_min_eig, worst_d = np.inf, -np.inf
    done = 0
    while done < trials:
        # random rank-2 positive operators, normalized into a POVM by T^{-1/2} . T^{-1/2}
        As = []
        for _ in range(3):
            X = rng.normal(size=(3, 2)) + 1j * rng.normal(size=(3, 2))
            As.append(X @ X.conj().T)
        T = sum(As)
        Ti = np.linalg.inv(psd_sqrt(T))
        Es = [Ti @ A @ Ti for A in As]
        assert np.allclose(sum(Es), np.eye(3), atol=1e-10)
        vs = []
        for E in Es:
            w, U = np.linalg.eigh(E)
            vs.append(U[:, 0] / np.linalg.norm(U[:, 0]))   # kernel vector (eigenvalue ~ 0)
            assert w[0] < 1e-10
        r = lambda i, j: abs(np.vdot(vs[i], vs[j]))
        C0 = np.array([[1, -r(0, 1), -r(0, 2)], [-r(0, 1), 1, -r(1, 2)], [-r(0, 2), -r(1, 2), 1]])
        d = r(0, 1)**2 + r(1, 2)**2 + r(0, 2)**2 + 2 * r(0, 1) * r(1, 2) * r(0, 2) - 1
        worst_min_eig = min(worst_min_eig, np.linalg.eigvalsh(C0)[0])
        worst_d = max(worst_d, d)
        done += 1
    assert worst_min_eig > -1e-9 and worst_d < 1e-9, (worst_min_eig, worst_d)
    return float(worst_min_eig), float(worst_d)


def random_ensemble(rho, k, rng):
    """Rank-one ensemble {p_t, v_t} with sum_t p_t v_t v_t^dag = rho (HJW: columns of
    rho^{1/2} U for a random k x k unitary-isometry)."""
    S = psd_sqrt(rho)
    Z = rng.normal(size=(k, 3)) + 1j * rng.normal(size=(k, 3))
    Q, _ = np.linalg.qr(Z)          # k x 3 isometry, Q^dag Q = I
    W = S @ Q.T                      # 3 x k, W W^dag = S Q^T conj(Q) S = rho
    ps, vs = [], []
    for t in range(k):
        w = W[:, t]
        p = np.vdot(w, w).real
        if p > 1e-15:
            ps.append(p)
            vs.append(w / np.sqrt(p))
    return np.array(ps), vs


def check_expectations(trials, rng):
    worst_gap = np.inf
    for _ in range(trials):
        lam = rng.dirichlet(np.ones(3))
        U, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
        rho = (U * lam) @ U.conj().T
        ens = [random_ensemble(rho, int(rng.integers(3, 7)), rng) for _ in range(3)]
        Er2, Etri, Ed = 0.0, 0.0, 0.0
        (p1, V1), (p2, V2), (p3, V3) = ens
        for a, va in zip(p1, V1):
            for b, vb in zip(p2, V2):
                for c, vc in zip(p3, V3):
                    w = a * b * c
                    r12, r23, r13 = abs(np.vdot(va, vb)), abs(np.vdot(vb, vc)), abs(np.vdot(va, vc))
                    Er2 += w * (r12**2 + r23**2 + r13**2)
                    Etri += w * r12 * r23 * r13
                    Ed += w * (r12**2 + r23**2 + r13**2 + 2 * r12 * r23 * r13 - 1)
        t2 = np.trace(rho @ rho).real
        t3 = np.trace(rho @ rho @ rho).real
        assert abs(Er2 - 3 * t2) < 1e-9
        assert Etri >= t3 - 1e-9
        bound = 3 * t2 + 2 * t3 - 1
        assert Ed >= bound - 1e-9 and bound >= 2 / 9 - 1e-12
        worst_gap = min(worst_gap, Ed - 2 / 9)
    return float(worst_gap)


if __name__ == '__main__':
    rng = np.random.default_rng(20261207)
    out = {
        'det_identity': check_det_identity(),
        'psd_decomposition_worst_min_eig_and_max_d': check_psd_decomposition(2000, rng),
        'expectation_worst_Ed_minus_2_over_9': check_expectations(300, rng),
    }
    print(out)
    print('ALL CHECKS PASSED')
