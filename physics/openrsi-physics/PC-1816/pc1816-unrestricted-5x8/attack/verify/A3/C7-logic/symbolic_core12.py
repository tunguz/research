#!/usr/bin/env python3
"""Symbolic (sympy) checks of the algebraic steps behind the closed-form criterion for core 12.

Notation: sigma_i = s_i^2 (Schmidt probabilities up to scale), sigma1 > sigma2 > sigma3 > 0,
K = diag(1/sigma_i).  For orthonormal p, q put w_i = conj(p_i) q_i (sum w = 0, |w_i| <= 1/2).
  L1(w) = sum sigma_i w_i  (= q-row of K^-1 against p, conjugated),  L2(w) = sum w_i / sigma_i,
  f = conj(L1) L2.
Steps checked:
  1. the pole-rule 2x2 determinant equals |p|^2|q|^2 - f (generic complex 3-vectors, K diagonal);
  2. imaginary parts: det of the 2x2 system for (Im w1, Im w2) is
     (s1-s3)(s2-s3)(s2-s1)/(s1 s2 s3) (nonzero for distinct sigma);
  3. on the hexagon edge w2 = 1/2, w1 = -t/2, w3 = -(1-t)/2: max_t Q = (s1-s2)^2(s2-s3)^2/(16 s1 s2^2 s3);
     on the edges w1 = 1/2 and w3 = 1/2, Q < 0 (sign of L1, L2 opposite);
  4. closed triangle region: with s1 = s2 + a, 0 <= a <= s3 (amplitudes),
     RHS/2 - LHS >= 0 where LHS = (s1^2-s2^2)(s2^2-s3^2), RHS = 4 s1 s2^2 s3.
"""
import json
import os

import sympy as sp

OUT = os.path.dirname(os.path.abspath(__file__))

if __name__ == '__main__':
    res = {}
    S1, S2, S3, t = sp.symbols('sigma1 sigma2 sigma3 t', positive=True)

    # 1. pole-rule determinant identity for diagonal K (kappa_i = 1/sigma_i), generic vectors B1, B2
    k = sp.symbols('k1:4', positive=True)
    K = sp.diag(*k)
    Kinv = sp.diag(*[1 / kk for kk in k])
    b1 = sp.Matrix(sp.symbols('b1_1:4')) + sp.I * sp.Matrix(sp.symbols('c1_1:4'))
    b2 = sp.Matrix(sp.symbols('b2_1:4')) + sp.I * sp.Matrix(sp.symbols('c2_1:4'))
    H = lambda a, b: (a.H * b)[0, 0]
    # B0 = x K^-1 B2 + y K B1 must be K-orthogonal to B1 and B2: rows (B1^* K ., B2^* K .)
    M = sp.Matrix([[H(b1, K * Kinv * b2), H(b1, K * K * b1)], [H(b2, K * Kinv * b2), H(b2, K * K * b1)]])
    p, q = b2, K * b1
    f = H(q, Kinv * p) * H(p, K * q)
    ident = sp.expand(M.det() - (f - H(p, p) * H(q, q)))
    res['1_det_equals_f_minus_norms'] = bool(sp.simplify(ident) == 0)

    # 2. imaginary-part system determinant
    A = sp.Matrix([[S1 - S3, S2 - S3], [1 / S1 - 1 / S3, 1 / S2 - 1 / S3]])
    d = sp.factor(sp.simplify(A.det()))
    res['2_imag_system_det'] = str(d)
    res['2_matches'] = bool(sp.simplify(d - (S1 - S3) * (S2 - S3) * (S2 - S1) / (S1 * S2 * S3)) == 0)

    # 3. max of Q on the middle edge and signs on the other edges
    L1 = lambda w: S1 * w[0] + S2 * w[1] + S3 * w[2]
    L2 = lambda w: w[0] / S1 + w[1] / S2 + w[2] / S3
    wmid = (-t / 2, sp.Rational(1, 2), -(1 - t) / 2)
    Q = sp.expand(L1(wmid) * L2(wmid))
    tstar = sp.solve(sp.diff(Q, t), t)
    assert len(tstar) == 1
    Qmax = sp.simplify(Q.subs(t, tstar[0]))
    target = (S1 - S2) ** 2 * (S2 - S3) ** 2 / (16 * S1 * S2 ** 2 * S3)
    res['3_Qmax_middle_edge'] = str(sp.factor(Qmax))
    res['3_Qmax_matches_formula'] = bool(sp.simplify(Qmax - target) == 0)
    res['3_Q_concave_in_t'] = str(sp.factor(sp.diff(Q, t, 2)))
    # t* lies in (0, 1): t* = (t_a + t_b)/2 with t_a = (s2-s3)/(s1-s3), t_b = t_a s1/s2
    ta = (S2 - S3) / (S1 - S3)
    res['3_tstar_is_mid_of_zeros'] = bool(sp.simplify(tstar[0] - (ta + ta * S1 / S2) / 2) == 0)
    # other edges: w1 = 1/2 (largest sigma) and w3 = 1/2 (smallest sigma): L1 * L2 < 0 on [0,1]
    w1e = (sp.Rational(1, 2), -t / 2, -(1 - t) / 2)
    w3e = (-t / 2, -(1 - t) / 2, sp.Rational(1, 2))
    # numeric spot-check of the signs over a grid of ordered spectra (symbolic sign proof is in the text)
    import random
    random.seed(1)
    neg_ok = True
    for _ in range(2000):
        a, b, c = sorted([random.uniform(1e-3, 1) for _ in range(3)], reverse=True)
        tv = random.uniform(0, 1)
        for we in (w1e, w3e):
            val = (L1(we) * L2(we)).subs({S1: a, S2: b, S3: c, t: tv})
            if val > 0:
                neg_ok = False
    res['3_other_edges_Q_nonpositive_spotcheck_2000'] = neg_ok
    # sign structure on edge w1 = 1/2: L1 = (s1 - t s2 - (1-t) s3)/2 > 0, L2 = (1/s1 - t/s2 - (1-t)/s3)/2 < 0
    # sign structure on edge w3 = 1/2: L1 = (s3 - t s1 - (1-t) s2)/2 < 0, L2 = (1/s3 - ...)/2 > 0

    # 4. closed triangle region inequality (amplitudes)
    s2, s3, a = sp.symbols('s2 s3 a', nonnegative=True)
    s1 = s2 + a
    LHS = (s1 ** 2 - s2 ** 2) * (s2 ** 2 - s3 ** 2)
    RHS = 4 * s1 * s2 ** 2 * s3
    gap = sp.expand(RHS / 2 - LHS)
    # gap = 2(s2+a)s2^2 s3 - a(2 s2 + a)(s2^2 - s3^2); with a = s3 - e (0 <= e <= s3):
    e = sp.symbols('e', nonnegative=True)
    gap_e = sp.expand(gap.subs(a, s3 - e))
    res['4_gap_RHS/2-LHS_with_a=s3-e'] = str(sp.factor(gap_e))
    # gap_e as a polynomial in (s2, s3, e): check all coefficients after substituting s3 = e + h (h >= 0)?
    # Direct argument: a(2s2+a)(s2^2-s3^2) <= s3(2s2+a)s2^2 <= 2 s3 (s2+a) s2^2.
    step1 = sp.expand(s3 * (2 * s2 + a) * s2 ** 2 - a * (2 * s2 + a) * (s2 ** 2 - s3 ** 2))
    step2 = sp.expand(2 * s3 * (s2 + a) * s2 ** 2 - s3 * (2 * s2 + a) * s2 ** 2)
    res['4_step1_(s3-a)(2s2+a)s2^2 + a(2s2+a)s3^2'] = bool(sp.simplify(
        step1 - ((s3 - a) * (2 * s2 + a) * s2 ** 2 + a * (2 * s2 + a) * s3 ** 2)) == 0)
    res['4_step2_equals_a_s3_s2^2'] = bool(sp.simplify(step2 - a * s3 * s2 ** 2) == 0)
    res['4_gap_equals_step1_plus_step2'] = bool(sp.simplify(gap - (step1 + step2)) == 0)
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(OUT, 'symbolic_core12.json'), 'w'), indent=1)
