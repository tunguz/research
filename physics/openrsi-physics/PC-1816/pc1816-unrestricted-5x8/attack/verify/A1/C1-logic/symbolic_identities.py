#!/usr/bin/env python3
"""Exact (sympy) checks of every algebraic identity used in the proof of condition (i).

Condition (i): Schmidt amplitudes s1 >= s2 >= s3 >= 0 of a pure two-qutrit state
supporting a pseudo-telepathy game must satisfy s1 < s2 + s3.

Identities checked symbolically (all variables generic; complex numbers split
into real and imaginary parts so that conjugation is exact):
  I1  Born rule: |<alpha (x) beta|psi>|^2 = |u_B^dag u_A|^2 with
      u_A = D^1/2 conj(alpha), u_B = D^1/2 beta, |psi> = sum_i s_i |ii>.
  I2  Frame identity: sum_k u_A,k u_A,k^dag = D^1/2 conj(sum_k alpha_k alpha_k^dag) D^1/2
      and sum_k u_B,k u_B,k^dag = D^1/2 (sum_k beta_k beta_k^dag) D^1/2
      (so both resolve D when the POVM resolves I).
  I3  Averaging: sum_k ||v_k||^2 * c_k = sum_k |v_k1|^2 = D_11, where c_k=|v_k1|^2/||v_k||^2.
  I4  Two-vector lemma algebra: for c,d in [0,1],
      sqrt(cd) - sqrt((1-c)(1-d)) > 0  <=>  c + d > 1   (via cd - (1-c)(1-d) = c+d-1).
      Plus the triangle/Cauchy-Schwarz step is checked numerically at the end.
  I5  Tied vectors: v = v1 (1,u): ||v||^2 = |v1|^2 (1 + |u|^2), so |v1|^2 = ||v||^2/2 <=> |u|^2 = 1.
  I6  Inner-product factorisation: v^dag v' = conj(v1) v1' (1 + u^dag u').
  I7  Antipodality: |u + u'|^2 = |u|^2 + |u'|^2 + 2 Re(u^dag u'); with |u|=|u'|=1 and
      u^dag u' = -1 this is 0, so u' = -u (exact, no Cauchy-Schwarz equality case needed).
  I8  Mean zero: (sum_k v_k v_k^dag)_{j1} = sum_k |v_k1|^2 u_kj for v_k = v_k1 (1, u_k),
      so a diagonal D forces sum_k |v_k1|^2 u_k = 0.
  I9  Real-linear functional: f(-u) = -f(u) for f(u) = <g, (Re u, Im u)>.
Writes results/symbolic.json.
"""
import json
import os
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))


def cvec(name, n):
    re = sp.symbols(f'{name}r0:{n}', real=True)
    im = sp.symbols(f'{name}i0:{n}', real=True)
    return [re[k] + sp.I * im[k] for k in range(n)]


def absq(z):
    return sp.expand(z * sp.conjugate(z))


def is_zero(expr):
    return sp.simplify(sp.expand(expr)) == 0


def main():
    out = {}
    s = sp.symbols('s1:4', positive=True)
    rs = [sp.sqrt(x) for x in s]

    # I1 Born rule
    al, be = cvec('a', 3), cvec('b', 3)
    psi_amp = sum(s[i] * sp.conjugate(al[i]) * sp.conjugate(be[i]) for i in range(3))  # <alpha beta|psi>
    uA = [rs[i] * sp.conjugate(al[i]) for i in range(3)]
    uB = [rs[i] * be[i] for i in range(3)]
    inner = sum(sp.conjugate(uB[i]) * uA[i] for i in range(3))
    out['I1_born_amplitude_equal'] = is_zero(psi_amp - inner)
    out['I1_born_prob_equal'] = is_zero(absq(psi_amp) - absq(inner))

    # I2 frame identity for K=2 rank-one vectors (linear in the outer products; K=2 is generic)
    K = 2
    A = [cvec(f'A{k}_', 3) for k in range(K)]
    B = [cvec(f'B{k}_', 3) for k in range(K)]
    okA = okB = True
    for j in range(3):
        for l in range(3):
            lhsA = sum(rs[j] * sp.conjugate(A[k][j]) * sp.conjugate(rs[l] * sp.conjugate(A[k][l])) for k in range(K))
            rhsA = rs[j] * rs[l] * sp.conjugate(sum(A[k][j] * sp.conjugate(A[k][l]) for k in range(K)))
            lhsB = sum(rs[j] * B[k][j] * sp.conjugate(rs[l] * B[k][l]) for k in range(K))
            rhsB = rs[j] * rs[l] * sum(B[k][j] * sp.conjugate(B[k][l]) for k in range(K))
            okA &= is_zero(lhsA - rhsA)
            okB &= is_zero(lhsB - rhsB)
    out['I2_frame_identity_alice'] = okA
    out['I2_frame_identity_bob'] = okB

    # I3 averaging (K=3 vectors)
    V = [cvec(f'V{k}_', 3) for k in range(3)]
    nrm = [sum(absq(x) for x in v) for v in V]
    c = [absq(v[0]) / n for v, n in zip(V, nrm)]
    out['I3_weighted_average_is_D11'] = is_zero(sum(n * ck for n, ck in zip(nrm, c)) - sum(absq(v[0]) for v in V))

    # I4 two-vector lemma algebra
    cc, dd = sp.symbols('c d', real=True)
    out['I4_cd_minus_(1-c)(1-d)_equals_c+d-1'] = is_zero(cc * dd - (1 - cc) * (1 - dd) - (cc + dd - 1))

    # I5 tied vectors
    v1 = sp.Symbol('v1r', real=True) + sp.I * sp.Symbol('v1i', real=True)
    u = cvec('u', 2)
    v = [v1, v1 * u[0], v1 * u[1]]
    nv = sum(absq(x) for x in v)
    out['I5_norm_factorises'] = is_zero(nv - absq(v1) * (1 + absq(u[0]) + absq(u[1])))

    # I6 inner product factorisation
    w1 = sp.Symbol('w1r', real=True) + sp.I * sp.Symbol('w1i', real=True)
    up = cvec('p', 2)
    w = [w1, w1 * up[0], w1 * up[1]]
    ip = sum(sp.conjugate(v[i]) * w[i] for i in range(3))
    udu = sum(sp.conjugate(u[i]) * up[i] for i in range(2))
    out['I6_inner_factorises'] = is_zero(ip - sp.conjugate(v1) * w1 * (1 + udu))

    # I7 antipodality identity
    lhs = sum(absq(u[i] + up[i]) for i in range(2))
    rhs = sum(absq(x) for x in u) + sum(absq(x) for x in up) + udu + sp.conjugate(udu)
    out['I7_norm_of_sum_identity'] = is_zero(lhs - rhs)

    # I8 mean zero: (sum v v^dag)_{j1} = sum |v1|^2 u_j for 3 vectors
    v1s = [sp.Symbol(f'x{k}r', real=True) + sp.I * sp.Symbol(f'x{k}i', real=True) for k in range(3)]
    us = [cvec(f'U{k}_', 2) for k in range(3)]
    vs = [[v1s[k], v1s[k] * us[k][0], v1s[k] * us[k][1]] for k in range(3)]
    ok8 = True
    for j in (1, 2):
        ent = sum(vs[k][j] * sp.conjugate(vs[k][0]) for k in range(3))
        ok8 &= is_zero(ent - sum(absq(v1s[k]) * us[k][j - 1] for k in range(3)))
    out['I8_offdiag_row_equals_weighted_transverse_sum'] = ok8

    # I9 real-linear functional is odd
    g = sp.symbols('g0:4', real=True)

    def f(z):
        return g[0] * sp.re(z[0]) + g[1] * sp.re(z[1]) + g[2] * sp.im(z[0]) + g[3] * sp.im(z[1])
    out['I9_functional_odd'] = is_zero(f([-x for x in u]) + f(u))

    # Numerical spot check of the two-vector lemma inequality (complex vectors, axis e1)
    rng = np.random.default_rng(1)
    worst = np.inf
    for _ in range(200000):
        x = rng.normal(size=3) + 1j * rng.normal(size=3)
        y = rng.normal(size=3) + 1j * rng.normal(size=3)
        x /= np.linalg.norm(x)
        y /= np.linalg.norm(y)
        cx, dy = abs(x[0]) ** 2, abs(y[0]) ** 2
        bound = np.sqrt(cx * dy) - np.sqrt((1 - cx) * (1 - dy))
        worst = min(worst, abs(np.vdot(x, y)) - bound)
    out['lemma_numeric_min_slack_200k'] = float(worst)
    out['all_symbolic_true'] = all(vv for kk, vv in out.items() if kk.startswith('I'))
    print(json.dumps(out, indent=1))
    assert out['all_symbolic_true'] and worst > -1e-12
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'symbolic.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
