"""Independent checks for claim L2 (round-two verification, lens: sources).

Claim L2 (track L): for two qutrits, a party with <= 3 inputs never allows a perfect
quantum strategy without a perfect classical one.  Sources: Zambrini Cruzeiro-Cabello,
arXiv:2611.36617v1 (Thm 1, App. C.3; <= 3 outcomes on two of the three settings) and
D. Titov, physics-commons-research @71702b5bd55a pc-1816/proof.md Secs. 1-3 (arbitrary
POVMs, Bob dimension <= 3).  This script checks the mathematical chain independently of
track L's script; it does not depend on any project file.

 A  exact (sympy): det C0 = -d.
 B  exact (sympy, Gaussian rationals): for three rank-one ensembles of one density rho
    (columns of W, W O1, W O2 with rational orthogonal O_k) the weighted sums satisfy
    E[r12^2] = tr rho^2 and E[<v1|v2><v2|v3><v3|v1>] = tr rho^3 exactly; and
    3 tr rho^2 + 2 tr rho^3 - 1 >= 2/9 exactly on these instances (power means).
 C  numerical (SDP, Clarabel): for random unit-vector triples in C^3,
    eps* = min over 3-outcome POVMs of sum_i <v_i|M_i|v_i> (equal to the least unavoidable
    common probability over all POVMs, after grouping outcomes).  Checks:
      d > 0  ==> eps* > 0 (qualitative chain), and eps* >= [d]_+^2/128 (Titov Sec. 1, Eq. 2);
      d <= 0 and sum r^2 < 1 ==> eps* ~ 0 (Caves-Fuchs-Schack sufficiency; consistency only).
 D  numerical end-to-end: random two-qutrit states (random Schmidt amplitudes, some
    mixed via purification on Alice's side is not needed: Bob's reduced state has rank <= 3)
    and three random rank-one Alice POVMs with K in {3..9} outcomes; enumerate all words,
    check E[d] >= 3 tr rho^2 + 2 tr rho^3 - 1 >= 2/9, and that the max-d word is not
    antidistinguishable (SDP eps* > 0, with an explicit dual witness Y <= P_i, tr Y > 0).
"""
import json
import sys
import time

import numpy as np
import sympy as sp
import cvxpy as cp


def check_A():
    r12, r13, r23 = sp.symbols('r12 r13 r23', real=True)
    C0 = sp.Matrix([[1, -r12, -r13], [-r12, 1, -r23], [-r13, -r23, 1]])
    d = r12**2 + r23**2 + r13**2 + 2 * r12 * r23 * r13 - 1
    return bool(sp.expand(C0.det() + d) == 0)


def rational_orthogonal(k, rng):
    """Cayley transform of a random rational skew-symmetric matrix: exact rational orthogonal."""
    S = sp.zeros(k, k)
    for i in range(k):
        for j in range(i + 1, k):
            q = sp.Rational(int(rng.integers(-5, 6)), int(rng.integers(1, 5)))
            S[i, j] = q
            S[j, i] = -q
    I = sp.eye(k)
    O = (I - S) * (I + S).inv()
    assert sp.simplify(O * O.T - I) == sp.zeros(k, k)
    return O


def check_B(trials, rng):
    out = []
    for _ in range(trials):
        k = int(rng.integers(3, 6))
        W = sp.Matrix(3, k, lambda i, j: sp.Rational(int(rng.integers(-4, 5)), 1)
                      + sp.I * sp.Rational(int(rng.integers(-4, 5)), 1))
        if W.rank() < 3:
            continue
        O1, O2 = rational_orthogonal(k, rng), rational_orthogonal(k, rng)
        Ws = [W, W * O1, W * O2]
        rho_un = sp.expand(W * W.H)
        for Wx in Ws[1:]:
            assert sp.expand(Wx * Wx.H - rho_un) == sp.zeros(3, 3)
        T = sp.nsimplify(sp.re(rho_un.trace()))
        rho = rho_un / T
        t2 = sp.nsimplify(sp.expand((rho * rho).trace()))
        t3 = sp.nsimplify(sp.expand((rho * rho * rho).trace()))
        cols = [[Wx[:, j] for j in range(k)] for Wx in Ws]
        ip = lambda a, b: sp.expand((a.H * b)[0, 0])
        # E[r12^2] with weights p_s = |w_s|^2/T : p_s p_t r_st^2 = |<w_s|w_t>|^2 / T^2
        E_r12sq = sp.nsimplify(sum(sp.expand(ip(a, b) * sp.conjugate(ip(a, b)))
                                   for a in cols[0] for b in cols[1]) / T**2)
        E_tri_signed = sp.nsimplify(sp.expand(sum(ip(a, b) * ip(b, c) * ip(c, a)
                                                  for a in cols[0] for b in cols[1]
                                                  for c in cols[2]) / T**3))
        ok_r2 = sp.simplify(E_r12sq - t2) == 0
        ok_t3 = sp.simplify(E_tri_signed - t3) == 0
        bound = sp.nsimplify(3 * t2 + 2 * t3 - 1)
        ok_29 = bool(bound - sp.Rational(2, 9) >= 0)
        # numerical value of E[r12 r23 r31] (moduli) >= tr rho^3 (triangle inequality)
        Wn = [np.array(Wx.evalf(), dtype=complex) for Wx in Ws]
        Tn = float(T)
        E_tri_mod = sum(abs(np.vdot(Wn[0][:, s], Wn[1][:, t]) * np.vdot(Wn[1][:, t], Wn[2][:, u])
                            * np.vdot(Wn[2][:, u], Wn[0][:, s]))
                        for s in range(k) for t in range(k) for u in range(k)) / Tn**3
        out.append({'k': k, 'E_r12sq_eq_tr_rho2_exact': bool(ok_r2),
                    'E_signed_triple_eq_tr_rho3_exact': bool(ok_t3),
                    'bound_3t2_2t3_minus1': str(bound), 'bound_ge_2_9_exact': ok_29,
                    'E_triple_moduli_float': float(E_tri_mod), 'tr_rho3_float': float(t3),
                    'triangle_ok': bool(E_tri_mod >= float(t3) - 1e-12)})
    return out


def min_exclusion_error(vs):
    """eps* = min sum_i <v_i|M_i|v_i> over POVMs {M_1,M_2,M_3} on C^n; also return dual Y."""
    n = vs[0].shape[0]
    Ms = [cp.Variable((n, n), hermitian=True) for _ in range(3)]
    Ps = [np.outer(v, v.conj()) for v in vs]
    cons = [M >> 0 for M in Ms] + [sum(Ms) == np.eye(n)]
    obj = cp.Minimize(cp.real(sum(cp.trace(M @ P) for M, P in zip(Ms, Ps))))
    prob = cp.Problem(obj, cons)
    prob.solve(solver=cp.CLARABEL)
    # dual: max tr Y s.t. Y <= P_i
    Y = cp.Variable((n, n), hermitian=True)
    dprob = cp.Problem(cp.Maximize(cp.real(cp.trace(Y))), [Ps[i] - Y >> 0 for i in range(3)])
    dprob.solve(solver=cp.CLARABEL)
    Yv = Y.value
    # verified dual lower bound: shift Y down so that P_i - Y' is PSD in floating point
    Yh = (Yv + Yv.conj().T) / 2
    shift = max(0.0, -min(np.linalg.eigvalsh(P - Yh)[0] for P in Ps))
    lb = float(np.real(np.trace(Yh)) - n * shift)
    return float(prob.value), float(dprob.value), lb


def dval(vs):
    r = lambda i, j: abs(np.vdot(vs[i], vs[j]))
    return r(0, 1)**2 + r(1, 2)**2 + r(0, 2)**2 + 2 * r(0, 1) * r(1, 2) * r(0, 2) - 1, \
        r(0, 1)**2 + r(1, 2)**2 + r(0, 2)**2


def rand_unit(n, rng):
    v = rng.normal(size=n) + 1j * rng.normal(size=n)
    return v / np.linalg.norm(v)


def check_C(trials, rng):
    rows = []
    for t in range(trials):
        mode = t % 3
        if mode == 0:
            vs = [rand_unit(3, rng) for _ in range(3)]
        else:
            base = rand_unit(3, rng)
            scale = rng.uniform(0.2, 1.5) if mode == 1 else rng.uniform(0.6, 3.0)
            vs = []
            for _ in range(3):
                v = base + scale * rand_unit(3, rng)
                vs.append(v / np.linalg.norm(v))
        d, S = dval(vs)
        eps, deps, lb = min_exclusion_error(vs)
        rows.append({'d': d, 'S': S, 'eps_primal': eps, 'eps_dual': deps, 'eps_lb': lb,
                     'titov_bound': max(d, 0.0)**2 / 128})
    pos = [r for r in rows if r['d'] > 1e-3]
    neg = [r for r in rows if r['d'] < -1e-3 and r['S'] < 1 - 1e-3]
    summary = {
        'trials': len(rows),
        'n_d_pos': len(pos),
        'n_d_neg_S_lt_1': len(neg),
        'qualitative_d_pos_implies_eps_pos': all(r['eps_lb'] > 0 for r in pos),
        'min_eps_lb_over_d_pos': min((r['eps_lb'] for r in pos), default=None),
        'titov_eq2_holds_all': all(r['eps_lb'] >= r['titov_bound'] - 1e-9 for r in pos),
        'min_ratio_eps_over_titov_bound': min((r['eps_lb'] / r['titov_bound'] for r in pos
                                              if r['titov_bound'] > 1e-8), default=None),
        'max_eps_when_d_neg_S_lt_1': max((r['eps_primal'] for r in neg), default=None),
        'max_primal_dual_gap': max(abs(r['eps_primal'] - r['eps_dual']) for r in rows),
    }
    return summary, rows


def random_rank_one_povm(K, rng):
    A = rng.normal(size=(K, 3)) + 1j * rng.normal(size=(K, 3))
    w, U = np.linalg.eigh(A.conj().T @ A)
    V = A @ (U * w**-0.5) @ U.conj().T          # K x 3 isometry
    es = [V[a, :].conj() for a in range(K)]      # sum_a e_a e_a^dag = I
    assert np.allclose(sum(np.outer(e, e.conj()) for e in es), np.eye(3), atol=1e-10)
    return es


def check_D(trials, rng):
    out = []
    for _ in range(trials):
        s = np.sqrt(rng.dirichlet(np.ones(3)))
        Ub, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
        M = np.diag(s) @ Ub.T                     # |psi> = sum_ij M_ij |i>|j>
        Ks = [int(rng.integers(3, 10)) for _ in range(3)]
        povms = [random_rank_one_povm(K, rng) for K in Ks]
        # Bob's unnormalised steered vector for Alice effect e e^dag: M^T conj(e)
        ens = []
        for es in povms:
            ps, vs = [], []
            for e in es:
                w = M.T @ e.conj()
                p = float(np.vdot(w, w).real)
                ps.append(p)
                vs.append(w / np.sqrt(p))
            ens.append((np.array(ps), vs))
        rho = M.T @ M.conj()
        assert np.allclose(sum(p * np.outer(v, v.conj()) for p, v in zip(*ens[0])), rho, atol=1e-10)
        t2 = float(np.trace(rho @ rho).real)
        t3 = float(np.trace(rho @ rho @ rho).real)
        Ed, best = 0.0, (-9, None)
        for a, (pa, va) in enumerate(zip(*ens[0])):
            for b, (pb, vb) in enumerate(zip(*ens[1])):
                for c, (pc, vc) in enumerate(zip(*ens[2])):
                    dd, _ = dval([va, vb, vc])
                    Ed += pa * pb * pc * dd
                    if dd > best[0]:
                        best = (dd, (a, b, c), [va, vb, vc])
        bound = 3 * t2 + 2 * t3 - 1
        eps, deps, lb = min_exclusion_error(best[2])
        out.append({'Ks': Ks, 'schmidt': s.tolist(), 'E_d': Ed, 'bound': bound,
                    'E_d_ge_bound': bool(Ed >= bound - 1e-10), 'bound_ge_2_9': bool(bound >= 2 / 9 - 1e-12),
                    'max_d': best[0], 'max_d_word': list(best[1]), 'eps_lb_max_d_word': lb,
                    'max_d_word_not_excludable': bool(lb > 0)})
    return out


if __name__ == '__main__':
    t0 = time.time()
    rng = np.random.default_rng(777)
    res = {'A_det_identity_exact': check_A()}
    B = check_B(6, rng)
    res['B_exact_ensemble_identities'] = B
    res['B_all_ok'] = all(r['E_r12sq_eq_tr_rho2_exact'] and r['E_signed_triple_eq_tr_rho3_exact']
                          and r['bound_ge_2_9_exact'] and r['triangle_ok'] for r in B)
    Csum, Crows = check_C(900, rng)
    res['C_sdp_summary'] = Csum
    D = check_D(40, rng)
    res['D_end_to_end'] = D
    res['D_all_ok'] = all(r['E_d_ge_bound'] and r['bound_ge_2_9'] and r['max_d_word_not_excludable'] for r in D)
    res['seconds'] = time.time() - t0
    with open(sys.argv[1] if len(sys.argv) > 1 else 'independent_check.json', 'w') as f:
        json.dump(res, f, indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ('B_exact_ensemble_identities', 'D_end_to_end')}, indent=1))
    print('B entries:', len(B), ' D entries:', len(D))
    ok = res['A_det_identity_exact'] and res['B_all_ok'] and Csum['qualitative_d_pos_implies_eps_pos'] and res['D_all_ok']
    print('QUALITATIVE CHAIN CHECKS', 'PASSED' if ok else 'FAILED')
    print('TITOV EQ2 CONSTANT CHECK', 'PASSED' if Csum['titov_eq2_holds_all'] else 'FAILED')
