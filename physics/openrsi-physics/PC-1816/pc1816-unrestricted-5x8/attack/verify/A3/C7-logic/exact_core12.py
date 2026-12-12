#!/usr/bin/env python3
"""Independent EXACT certificate for claim C7 (core 12 realizable at a metric outside the
triangle region), written from scratch (does not import the track's code).

Model (steered picture, as in region_real.py after s = Lambda conj(phi)): each setting is a
K-orthonormal basis (K = G^{-1}); a core edge u-v means u^* v = 0 (Hermitian).  Only
orthogonality matters, so vectors are left UNNORMALIZED: we check exactly that
  * within each setting the three vectors are pairwise K-orthogonal and nonzero,
  * every core edge has Hermitian inner product exactly 0,
using sympy arithmetic in Q(sqrt 3) (all vectors here are real).

Then the exact spectrum of K, the Schmidt amplitudes s_i ~ kappa_i^(-1/2), the triangle test
and s1/s3 <= 26 are evaluated in closed form, and the realization is re-expressed in the
phi-picture used by region_real.py (orthonormal phi, edges phi_a^* G phi_b = 0, G diagonal)
with 60-digit mpmath arithmetic.
"""
import json
import os

import mpmath as mp
import sympy as sp

OUT = os.path.dirname(os.path.abspath(__file__))
STATE = ('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/'
         'attack/state/cegar5x8/results/state.json')


def z(e):
    return sp.nsimplify(sp.radsimp(sp.simplify(e))) == 0


if __name__ == '__main__':
    st = json.load(open(STATE))
    core = sorted(tuple(sorted(map(tuple, e))) for e in st['cores'][12])
    info = st['core_info'][12]
    names = {0: 'A', 1: 'B', 2: 'C'}
    core_txt = ['%s%d-%s%d' % (names[u[0]], u[1], names[v[0]], v[1]) for u, v in core]
    print('core 12 from state.json:', core_txt, 'kind:', info['kind'])

    r3 = sp.sqrt(3)
    K = sp.Matrix([[1, sp.Rational(2, 3), r3 / 2], [sp.Rational(2, 3), 1, r3 / 2], [r3 / 2, r3 / 2, 1]])
    Ki = sp.simplify(K.inv())
    e1, e2, e3 = sp.eye(3)[:, 0], sp.eye(3)[:, 1], sp.eye(3)[:, 2]
    ip = lambda a, b: sp.simplify((a.T * b)[0, 0])          # real vectors: Hermitian = bilinear
    kp = lambda a, b: sp.simplify((a.T * K * b)[0, 0])
    cross = lambda a, b: sp.Matrix(a).cross(sp.Matrix(b))

    # p = e1 = B2, q = e2 = K B1 (p ⊥ q); B0 in span{K^-1 B2, K B1} and K-orthogonal to B1, B2
    B2 = e1
    B1 = Ki * e2
    x, y = sp.symbols('x y')
    cand = x * (Ki * B2) + y * (K * B1)
    eqs = [kp(B1, cand), kp(B2, cand)]
    Mx = sp.Matrix([[sp.diff(eq, x), sp.diff(eq, y)] for eq in eqs])
    detM = sp.simplify(Mx.det())
    ns = Mx.nullspace()
    assert detM == 0 and len(ns) == 1, (detM, ns)
    B0 = sp.simplify(ns[0][0] * (Ki * B2) + ns[0][1] * (K * B1))
    C0 = Ki * B2
    C1 = K * B1
    C2 = Ki * cross(C0, C1)          # K C2 ⊥ C0, C1  <=>  C2 K-orthogonal to C0, C1
    A1 = K * B0
    A0 = sp.simplify(e3 - A1 * (kp(A1, e3) / kp(A1, A1)))   # K-Gram-Schmidt of e3 (as the track's script)
    A2 = Ki * cross(A0, A1)
    S = {0: [A0, A1, A2], 1: [B0, B1, B2], 2: [C0, C1, C2]}

    checks = {}
    # within-setting K-orthogonality and nonzero K-norms
    for xs in S:
        for i in range(3):
            nrm = kp(S[xs][i], S[xs][i])
            assert nrm.is_positive, (xs, i, nrm)
            for j in range(i + 1, 3):
                assert z(kp(S[xs][i], S[xs][j])), (xs, i, j)
    checks['within_setting_K_orthogonal_exact'] = True
    # core edges (Hermitian inner product exactly zero)
    for (xa, ia), (xb, ib) in core:
        val = ip(S[xa][ia], S[xb][ib])
        assert z(val), ((xa, ia), (xb, ib), val)
    checks['core_edges_exact_zero'] = True
    # which other cross-setting pairs happen to be orthogonal (extra edges are allowed)
    extra = []
    for xa in S:
        for xb in S:
            if xb <= xa:
                continue
            for ia in range(3):
                for ib in range(3):
                    if ((xa, ia), (xb, ib)) in core:
                        continue
                    if z(ip(S[xa][ia], S[xb][ib])):
                        extra.append('%s%d-%s%d' % (names[xa], ia, names[xb], ib))
    checks['extra_orthogonal_pairs'] = extra
    # no two rays from different settings coincide (exact: cross product nonzero)
    par = []
    for xa in S:
        for xb in S:
            if xb <= xa:
                continue
            for ia in range(3):
                for ib in range(3):
                    cr = cross(S[xa][ia], S[xb][ib])
                    if all(z(c) for c in cr):
                        par.append('%s%d~%s%d' % (names[xa], ia, names[xb], ib))
    checks['coincident_rays_across_settings'] = par
    dmin = min((1 - float(sp.N(ip(S[xa][ia], S[xb][ib]) ** 2 / (ip(S[xa][ia], S[xa][ia]) * ip(S[xb][ib], S[xb][ib])), 30)),
                '%s%d~%s%d' % (names[xa], ia, names[xb], ib))
               for xa in S for xb in S if xb > xa for ia in range(3) for ib in range(3))
    checks['least_ray_distance_across_settings'] = [dmin[0], dmin[1]]

    # pole-rule function f(p, q) for p = e1, q = e2 and positivity of K
    f = sp.simplify((e2.T * Ki * e1)[0, 0] * (e1.T * K * e2)[0, 0])
    minors = [sp.simplify(K[:k, :k].det()) for k in (1, 2, 3)]
    assert f == 1 and all(mm.is_positive for mm in minors)

    # exact spectrum and Schmidt amplitudes
    lam = sp.symbols('lam')
    cp = sp.factor(K.charpoly(lam).as_expr())
    ev = sp.solve(sp.Poly(K.charpoly(lam).as_expr() * 18, lam), lam)
    ev = sorted(ev, key=lambda e: float(e))                  # kappa_min < kappa_mid < kappa_max
    sig = [sp.radsimp(1 / e) for e in ev]                   # sigma_i = s_i^2 (descending)
    s1, s2, s3 = [sp.sqrt(sg) for sg in sig]
    # triangle test in exact form: s1 >= s2 + s3  <=>  sig1 >= (s2 + s3)^2 = sig2 + sig3 + 2 sqrt(sig2 sig3)
    tri_lhs = sp.simplify(sig[0] - sig[1] - sig[2])         # must be >= 2 sqrt(sig2 sig3) > 0
    tri_rhs_sq = sp.simplify(4 * sig[1] * sig[2])
    tri_viol = bool(tri_lhs.is_positive) and sp.simplify(tri_lhs ** 2 - tri_rhs_sq).is_positive
    ratio13 = sp.simplify(s1 / s3)                            # = sqrt(sig1/sig3)
    ratio_ok = sp.simplify(sig[0] - 26 ** 2 * sig[2]).is_negative
    # closed-form criterion derived in criterion_core12.py:
    #   realizable at spectrum sigma  <=>  (sig1-sig2)(sig2-sig3) >= 4 sig2 sqrt(sig1 sig3)
    critL = sp.simplify((sig[0] - sig[1]) * (sig[1] - sig[2]))
    critR = sp.simplify(4 * sig[1] * sp.sqrt(sig[0] * sig[2]))

    # phi-picture (region_real convention): G = diag(sigma) in K's eigenbasis, phi = Lambda^-1 conj(U^* v)
    mp.mp.dps = 60
    Kn = mp.matrix([[mp.mpf(1), mp.mpf(2) / 3, mp.sqrt(3) / 2], [mp.mpf(2) / 3, 1, mp.sqrt(3) / 2],
                    [mp.sqrt(3) / 2, mp.sqrt(3) / 2, 1]])
    E, U = mp.eigsy(Kn)
    order = sorted(range(3), key=lambda i: E[i])
    E = [E[i] for i in order]
    U = mp.matrix([[U[r, c] for c in order] for r in range(3)])
    g = [1 / e for e in E]
    gsum = sum(g)
    g = [gi / gsum for gi in g]                                # normalized: Schmidt probabilities
    lamd = [mp.sqrt(gi) for gi in g]
    scale = mp.sqrt(gsum)                                      # K -> K * gsum keeps all zero patterns
    phi = {}
    for xs in S:
        cols = []
        for i in range(3):
            v = mp.matrix([mp.mpf(sp.N(S[xs][i][r], 70)) for r in range(3)])
            nv = mp.sqrt((v.T * Kn * v)[0])
            v = v / nv / scale                                 # K'-normalized with K' = K * gsum
            w = U.T * v                                        # eigenbasis coordinates
            cols.append(mp.matrix([w[r] / lamd[r] for r in range(3)]))   # real: conj trivial
        phi[xs] = cols
    resI = max(abs((phi[xs][i].T * phi[xs][j])[0] - (1 if i == j else 0))
               for xs in phi for i in range(3) for j in range(3))
    resG = max(abs(sum(phi[xa][ia][r] * g[r] * phi[xb][ib][r] for r in range(3)))
               for (xa, ia), (xb, ib) in core)
    amps = [mp.sqrt(gi / g[0]) for gi in g]

    out = {
        'core_index': 12, 'core_edges': core_txt, 'core_kind_in_state': info['kind'],
        'checks_exact': checks,
        'f_exact': str(f), 'K_leading_minors': [str(mm) for mm in minors],
        'K_char_poly': str(cp),
        'K_eigenvalues_exact_ascending': [str(e) for e in ev],
        'sigma_exact_s_i_squared_descending': [str(sg) for sg in sig],
        'triangle_violated_exact (s1 > s2+s3)': bool(tri_viol),
        's1_over_s3_exact': str(ratio13), 's1_over_s3_float': float(sp.N(ratio13, 30)),
        's1<=26*s3_exact': bool(ratio_ok),
        'criterion_lhs_(sig1-sig2)(sig2-sig3)': str(critL), 'criterion_rhs_4sig2sqrt(sig1sig3)': str(critR),
        'criterion_holds': bool(sp.simplify(critL ** 2 - critR ** 2).is_positive and critL.is_positive),
        'Qmax_exact': str(sp.nsimplify(sp.simplify(critL ** 2 / (16 * sig[0] * sig[1] ** 2 * sig[2])))),
        'phi_picture_amplitudes_s1_1': [float(a) for a in amps],
        'phi_picture_triangle_slack': float(amps[1] + amps[2] - 1),
        'phi_picture_max_orthonormality_residual_60digits': mp.nstr(resI, 5),
        'phi_picture_max_G_edge_residual_60digits': mp.nstr(resG, 5),
    }
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(OUT, 'exact_core12.json'), 'w'), indent=1)
