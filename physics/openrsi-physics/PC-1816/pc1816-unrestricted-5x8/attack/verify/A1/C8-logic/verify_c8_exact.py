#!/usr/bin/env python3
"""Exact (sympy) audit of claim C8: the tie-break step in condition (i) is necessary.

Claim: with D = diag(2,1,1) and the tied frame {(1,+-1,0),(1,0,+-1)}/sqrt2, choosing an
arbitrary vector with half its squared norm on e1 in two differently ordered copies can
return (1,1,0)/sqrt2 and (1,-1,0)/sqrt2, which are orthogonal; the functional rule always
avoids this.

Checks (all exact rational/algebraic arithmetic):
 E1  V resolves diag(2,1,1) exactly and s1 = s2 + s3 (tie case).
 E2  every vector is tied: |v1|^2 = |v|^2/2, i.e. normalized overlap c = 1/2 (no strict vector).
 E3  averaging identities used by the proof: sum |v|^2 c = s1, sum |v|^2 = trD, so the weighted
     mean of c is 1/2; weighted mean of transverse vectors u = (v2,v3)/v1 is 0.
 E4  naive 'first vector of maximal overlap' rule on V and on V[[1,0,2,3]] returns
     (1,1,0)/sqrt2 and (1,-1,0)/sqrt2; exact inner product 0.
 E5  realization as an actual quantum strategy (independent full 9-dim Born rule):
     state (2|00>+|11>+|22>)/sqrt6, Alice POVM {conj(D^-1/2 v_k)}, Bob POVM {D^-1/2 v_k}
     (both exact POVMs).  p(naive pair) = 0, and p(k,l) = |v_l^dag v_k|^2 / 6 for all 16 pairs.
 E6  functional rule: every real functional f on C^2 = R^4 that is nonzero on the four transverse
     vectors falls in one of 4 sign classes (sign f0, sign f1); for each class and EVERY choice
     among positive-valued vectors in each copy (not only argmax), the selections are
     non-orthogonal.  Also the 'pairwise' version over both copies used as Alice AND Bob.
 E7  the orthogonal pairs inside V are exactly the antipodal-transverse pairs (u' = -u).
 E8  symbolic lemma: for v = a(1,u), v' = b(1,u') with |u| = |u'| = 1,
     v^dag v' = conj(a) b (1 + u^dag u') and Re(1 + u^dag u') = |u + u'|^2 / 2,
     so v ⟂ v'  <=>  u' = -u.
Writes results/exact.json.
"""
import itertools
import json
import os

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))


def herm_inner(x, y):
    """x^dag y for sympy column matrices."""
    return sp.simplify((x.H * y)[0, 0])


def main():
    out = {}
    r2 = sp.sqrt(2)
    raw = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1)]
    V1 = [sp.Matrix(t) / r2 for t in raw]
    order2 = [1, 0, 2, 3]
    V2 = [V1[i] for i in order2]
    Dfr = sp.diag(2, 1, 1)

    # E1
    S = sp.zeros(3, 3)
    for v in V1:
        S += v * v.H
    S = sp.simplify(S)
    out['E1_sum_vvdag'] = [[str(S[i, j]) for j in range(3)] for i in range(3)]
    out['E1_resolves_diag211'] = bool(S == Dfr)
    out['E1_tie_s1_eq_s2_plus_s3'] = bool(Dfr[0, 0] == Dfr[1, 1] + Dfr[2, 2])
    assert out['E1_resolves_diag211'] and out['E1_tie_s1_eq_s2_plus_s3']

    # E2: normalized overlaps with e1
    e1 = sp.Matrix([1, 0, 0])
    cs = [sp.simplify(sp.Abs(herm_inner(e1, v)) ** 2 / herm_inner(v, v)) for v in V1]
    out['E2_normalized_overlaps_c'] = [str(c) for c in cs]
    assert all(c == sp.Rational(1, 2) for c in cs)
    sq1 = [sp.simplify(sp.Abs(v[0]) ** 2) for v in V1]
    sqn = [sp.simplify(herm_inner(v, v)) for v in V1]
    out['E2_v1_sq_equals_half_sqnorm'] = all(sp.simplify(a - b / 2) == 0 for a, b in zip(sq1, sqn))
    assert out['E2_v1_sq_equals_half_sqnorm']

    # E3: averaging identities
    trD = Dfr.trace()
    wmean_c = sp.simplify(sum(n * c for n, c in zip(sqn, cs)) / sum(sqn))
    out['E3_weighted_mean_c'] = str(wmean_c)
    out['E3_s1_over_trD'] = str(sp.Rational(Dfr[0, 0], trD))
    assert wmean_c == sp.Rational(1, 2) == sp.Rational(Dfr[0, 0], trD)
    U = [sp.Matrix([v[1] / v[0], v[2] / v[0]]) for v in V1]
    out['E3_transverse_vectors_u'] = [[str(x) for x in u] for u in U]
    wmean_u = sp.simplify(sum((w * u for w, u in zip(sq1, U)), sp.zeros(2, 1)))
    out['E3_weighted_sum_u'] = [str(x) for x in wmean_u]
    assert wmean_u == sp.zeros(2, 1)
    assert all(sp.simplify(herm_inner(u, u)) == 1 for u in U)

    # E4: naive rule = first index of maximal normalized overlap
    def naive(frame):
        c = [sp.simplify(sp.Abs(herm_inner(e1, v)) ** 2 / herm_inner(v, v)) for v in frame]
        m = max(c)
        return next(i for i, ci in enumerate(c) if ci == m)

    k1, k2 = naive(V1), naive(V2)
    sel1, sel2 = V1[k1], V2[k2]
    out['E4_naive_copy1'] = [str(x) for x in sel1]
    out['E4_naive_copy2'] = [str(x) for x in sel2]
    out['E4_naive_inner_exact'] = str(herm_inner(sel1, sel2))
    assert list(sel1) == list(sp.Matrix([1, 1, 0]) / r2)
    assert list(sel2) == list(sp.Matrix([1, -1, 0]) / r2)
    assert herm_inner(sel1, sel2) == 0

    # E5: actual quantum strategy, full Born rule in C^3 (x) C^3 (index 3i+j)
    s = sp.Matrix([2, 1, 1]) / sp.sqrt(6)
    psi = sp.zeros(9, 1)
    for i in range(3):
        psi[3 * i + i] = s[i]
    assert sp.simplify((psi.H * psi)[0, 0]) == 1
    Dmh = sp.diag(1 / r2, 1, 1)                 # diag(2,1,1)^(-1/2); overall scale cancels
    alphas = [(Dmh * v).conjugate() for v in V1]
    betas = [Dmh * v for v in V1]
    PA = sp.simplify(sum((a * a.H for a in alphas), sp.zeros(3, 3)))
    PB = sp.simplify(sum((b * b.H for b in betas), sp.zeros(3, 3)))
    out['E5_alice_povm_sums_to_I'] = bool(PA == sp.eye(3))
    out['E5_bob_povm_sums_to_I'] = bool(PB == sp.eye(3))
    assert out['E5_alice_povm_sums_to_I'] and out['E5_bob_povm_sums_to_I']
    ptab = [[None] * 4 for _ in range(4)]
    total = 0
    for k, a in enumerate(alphas):
        for l, b in enumerate(betas):
            E = sp.kronecker_product(a * a.H, b * b.H)
            p = sp.nsimplify(sp.simplify((psi.H * E * psi)[0, 0]))
            ptab[k][l] = p
            total += p
            pred = sp.simplify(sp.Abs(herm_inner(V1[l], V1[k])) ** 2 / 6)
            assert sp.simplify(p - pred) == 0, (k, l, p, pred)
    out['E5_born_table_p[k][l]'] = [[str(x) for x in row] for row in ptab]
    out['E5_born_total'] = str(sp.simplify(total))
    assert sp.simplify(total) == 1
    # naive: Alice uses copy 1 (order V1), Bob uses copy 2 (order V2) -> original indices
    kA, kB = k1, order2[k2]
    out['E5_naive_pair_original_indices'] = [kA, kB]
    out['E5_naive_pair_probability'] = str(ptab[kA][kB])
    assert ptab[kA][kB] == 0

    # E6: functional rule, all sign classes, all positive choices
    #     f(u) = f0 Re u1 + f1 Re u2 + f2 Im u1 + f3 Im u2; all u here are real, so f(u) depends
    #     on (f0, f1) only and 'nonzero on all u' <=> f0 != 0 and f1 != 0.
    worst = None
    classes = []
    for sg0, sg1 in itertools.product([1, -1], repeat=2):
        f0, f1 = sp.Integer(sg0) * sp.Rational(3, 7), sp.Integer(sg1) * sp.Rational(5, 11)
        fvals = [f0 * sp.re(u[0]) + f1 * sp.re(u[1]) for u in U]
        assert all(fv != 0 for fv in fvals)
        P1 = [i for i in range(4) if fvals[i] > 0]
        P2 = [j for j, i in enumerate(order2) if fvals[i] > 0]   # same vectors, copy-2 indexing
        assert P1 and P2
        cls_min = None
        # cross-copy (Alice copy1 vs Bob copy2) and also both-ways / same-copy pairs
        for i in P1:
            for j in P2:
                ip = sp.simplify(sp.Abs(herm_inner(V1[i], V2[j])) ** 2)
                assert ip != 0
                cls_min = ip if cls_min is None else sp.Min(cls_min, ip)
        classes.append(dict(signs=[sg0, sg1], positive_copy1=P1, positive_copy2=P2,
                            min_sq_inner_over_all_positive_choices=str(cls_min)))
        worst = cls_min if worst is None else sp.Min(worst, cls_min)
    out['E6_functional_classes'] = classes
    out['E6_min_sq_inner_any_functional_any_positive_choice'] = str(worst)
    assert worst > 0

    # E7: orthogonal pairs in V are exactly antipodal transverse pairs
    orth = [(i, j) for i in range(4) for j in range(4) if herm_inner(V1[i], V1[j]) == 0]
    anti = [(i, j) for i in range(4) for j in range(4) if sp.simplify(U[i] + U[j]) == sp.zeros(2, 1)]
    out['E7_orthogonal_pairs'] = orth
    out['E7_antipodal_transverse_pairs'] = anti
    assert sorted(orth) == sorted(anti)

    # E8: symbolic lemma
    x1, y1, x2, y2, x3, y3, x4, y4 = sp.symbols('x1 y1 x2 y2 x3 y3 x4 y4', real=True)
    a, b = sp.symbols('a b')
    u = sp.Matrix([x1 + sp.I * y1, x2 + sp.I * y2])
    up = sp.Matrix([x3 + sp.I * y3, x4 + sp.I * y4])
    v = a * sp.Matrix([1, u[0], u[1]])
    vp = b * sp.Matrix([1, up[0], up[1]])
    lhs = sp.expand((v.H * vp)[0, 0])
    rhs = sp.expand(sp.conjugate(a) * b * (1 + (u.H * up)[0, 0]))
    out['E8_factorization_holds'] = bool(sp.simplify(lhs - rhs) == 0)
    nu = (u.H * u)[0, 0]
    nup = (up.H * up)[0, 0]
    re_term = sp.re(sp.expand(1 + (u.H * up)[0, 0]))
    sum_sq = sp.expand(((u + up).H * (u + up))[0, 0])
    # identity: |u+u'|^2 = |u|^2 + |u'|^2 + 2 Re(u^dag u');  with |u| = |u'| = 1 -> 2 Re(1 + u^dag u')
    ident = sp.simplify(sp.expand(sum_sq - (nu + nup + 2 * (re_term - 1))))
    out['E8_norm_identity_holds'] = bool(ident == 0)
    assert out['E8_factorization_holds'] and out['E8_norm_identity_holds']

    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    with open(os.path.join(HERE, 'results', 'exact.json'), 'w') as fh:
        json.dump(out, fh, indent=1, default=str)
    for k_, v_ in out.items():
        print(k_, ':', v_)
    print('ALL EXACT CHECKS PASSED')


if __name__ == '__main__':
    main()
