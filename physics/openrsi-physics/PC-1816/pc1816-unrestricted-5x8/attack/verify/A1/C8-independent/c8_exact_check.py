#!/usr/bin/env python3
"""Independent EXACT re-check of claim C8 (track A1, condition (i) tie-break).

Claim C8: with D = diag(2,1,1) (Schmidt amplitudes s = (2,1,1)/sqrt6, so s1 = s2+s3)
and the tied frame {(1,+-1,0),(1,0,+-1)}/sqrt2, choosing an arbitrary vector with half
its squared norm on e1 in two differently ordered copies can return (1,1,0)/sqrt2 and
(1,-1,0)/sqrt2, which are orthogonal; the functional tie-break rule always avoids this.

Everything here is written from scratch (sympy exact arithmetic); nothing is imported
from the track's scripts.  Parts:
  1. frame identity sum v v^dag = D, every c = |v1|^2/|v|^2 = 1/2, tie s1 = s2 + s3.
  2. explicit two-party realisation: normalised 9-dim state, Alice/Bob rank-one POVMs
     obtained from the frame, completeness, and the 4x4 Born table computed directly as
     <psi|A_a (x) B_b|psi> with an explicit Kronecker product (no filtered-frame shortcut);
     then the filtered vectors are recomputed from the POVMs and compared with the frame.
  3. naive rules on all 24 x 24 orderings of the Alice copy and the Bob copy; the support
     game V(a,b) = [p(a,b) > 0] is won with probability 1 by the quantum strategy, and the
     naive deterministic strategy loses it whenever it picks an antipodal pair.
  4. functional tie-break, exhaustive for this frame: every admissible real-linear f on
     C^2 = R^4 (only sign(a), sign(c) matter here), every ordering, every eligible choice,
     any number of copies.
  5. symbolic identities behind 'the functional rule always avoids this' in general.
Writes results/c8_exact.json.
"""
import itertools
import json
import os
import time

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
I = sp.I


def H(v):
    return v.conjugate().T


def kron(A, B):
    ra, ca = A.shape
    rb, cb = B.shape
    K = sp.zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            for k in range(rb):
                for l in range(cb):
                    K[i * rb + k, j * cb + l] = A[i, j] * B[k, l]
    return K


def is_zero(x):
    return sp.simplify(sp.expand(x)) == 0


def main():
    t0 = time.time()
    res = {}
    r2 = sp.sqrt(2)

    # ---------------- Part 1: the frame in the D-picture ----------------
    W = [sp.Matrix([1, 1, 0]), sp.Matrix([1, -1, 0]), sp.Matrix([1, 0, 1]), sp.Matrix([1, 0, -1])]
    names = ['(1,1,0)', '(1,-1,0)', '(1,0,1)', '(1,0,-1)']
    V = [w / r2 for w in W]
    D = sp.diag(2, 1, 1)
    S = sp.zeros(3)
    for v in V:
        S += v * H(v)
    S = S.applyfunc(sp.simplify)
    assert S == D, S
    cvals = [sp.simplify(abs(v[0]) ** 2 / (H(v) * v)[0]) for v in V]
    assert all(c == sp.Rational(1, 2) for c in cvals)
    s_unnorm = [2, 1, 1]
    assert s_unnorm[0] == s_unnorm[1] + s_unnorm[2]
    # max c equals s1/trD = 1/2: the averaging step gives no strict-majority vector
    assert sp.Rational(s_unnorm[0], sum(s_unnorm)) == sp.Rational(1, 2)
    gram = sp.Matrix(4, 4, lambda i, j: sp.simplify((H(V[i]) * V[j])[0]))
    zero_pairs = [(names[i], names[j]) for i in range(4) for j in range(4) if gram[i, j] == 0]
    res['part1'] = {
        'sum_vvdag_equals_diag211': True,
        'c_values': [str(c) for c in cvals],
        'tie_s1_eq_s2_plus_s3': True,
        'gram_matrix': [[str(gram[i, j]) for j in range(4)] for i in range(4)],
        'orthogonal_ordered_pairs': zero_pairs,
        'inner_(1,1,0)_(1,-1,0)': str(gram[0, 1]),
    }

    # ---------------- Part 2: explicit two-party realisation ----------------
    s = [sp.Integer(2) / sp.sqrt(6), 1 / sp.sqrt(6), 1 / sp.sqrt(6)]
    assert sp.simplify(sum(x ** 2 for x in s)) == 1
    Dn = sp.diag(*s)
    Dn_mhalf = sp.diag(*[1 / sp.sqrt(x) for x in s])
    Dn_half = sp.diag(*[sp.sqrt(x) for x in s])
    scale = sp.root(6, 4)  # frame resolving the normalised D: v / 6^(1/4)
    Vn = [v / scale for v in V]
    Sn = sp.zeros(3)
    for v in Vn:
        Sn += v * H(v)
    assert (Sn - Dn).applyfunc(sp.simplify) == sp.zeros(3)
    alphas = [(Dn_mhalf * v).conjugate().applyfunc(sp.simplify) for v in Vn]  # Alice: conj absorbed
    betas_base = [(Dn_mhalf * v).applyfunc(sp.simplify) for v in Vn]            # Bob
    A = [a * H(a) for a in alphas]
    B = [b * H(b) for b in betas_base]
    for P in (A, B):
        tot = sp.zeros(3)
        for e in P:
            tot += e
        assert tot.applyfunc(sp.simplify) == sp.eye(3), tot
    psi = sp.zeros(9, 1)
    for i in range(3):
        psi[i * 3 + i, 0] = s[i]
    assert sp.simplify((H(psi) * psi)[0]) == 1
    # Born table p[a][b] for Alice outcome a and Bob outcome b (indices into the base list)
    p = [[sp.nsimplify(sp.simplify((H(psi) * kron(A[a], B[b]) * psi)[0])) for b in range(4)]
         for a in range(4)]
    total = sp.simplify(sum(sum(row) for row in p))
    assert total == 1, total
    # recompute filtered vectors from the POVMs and compare with the frame
    uA = [(Dn_half * a.conjugate()).applyfunc(sp.simplify) for a in alphas]
    uB = [(Dn_half * b).applyfunc(sp.simplify) for b in betas_base]
    for k in range(4):
        assert (uA[k] - Vn[k]).applyfunc(sp.simplify) == sp.zeros(3, 1)
        assert (uB[k] - Vn[k]).applyfunc(sp.simplify) == sp.zeros(3, 1)
    # Born probability equals |u_B^dag u_A|^2 for every pair (representation check)
    for a in range(4):
        for b in range(4):
            q = sp.simplify(abs((H(uB[b]) * uA[a])[0]) ** 2)
            assert sp.simplify(q - p[a][b]) == 0
    res['part2'] = {
        'state_amplitudes': [str(x) for x in s],
        'alice_povm_vectors': [[str(x) for x in a] for a in alphas],
        'bob_povm_vectors': [[str(x) for x in b] for b in betas_base],
        'povm_completeness_exact': True,
        'born_table_p[a][b]': [[str(x) for x in row] for row in p],
        'sum_of_table': str(total),
        'filtered_vectors_match_frame': True,
        'born_equals_filtered_overlap_squared': True,
    }

    # ---------------- Part 3: naive selections ----------------
    perms = list(itertools.permutations(range(4)))

    def first_max_c(order):
        cs = [cvals[k] for k in order]
        mx = max(cs)
        return order[cs.index(mx)]

    def last_max_c(order):
        cs = [cvals[k] for k in order]
        mx = max(cs)
        return order[len(cs) - 1 - cs[::-1].index(mx)]

    naive_stats = {}
    for rule_name, rule in (('first_index_attaining_max_c', first_max_c),
                            ('last_index_attaining_max_c', last_max_c)):
        lose = 0
        for pa in perms:
            for pb in perms:
                a, b = rule(pa), rule(pb)
                if p[a][b] == 0:
                    lose += 1
        naive_stats[rule_name] = {'ordering_pairs': len(perms) ** 2, 'losing_ordering_pairs': lose}
    # the specific copies of the claim: Alice order (1,1,0),(1,-1,0),..., Bob order swapped
    pa, pb = (0, 1, 2, 3), (1, 0, 2, 3)
    a, b = first_max_c(pa), first_max_c(pb)
    spec = {'alice_order': [names[k] for k in pa], 'bob_order': [names[k] for k in pb],
            'naive_alice_pick': names[a], 'naive_bob_pick': names[b],
            'exact_inner_product': str(gram[a, b]), 'exact_born_probability': str(p[a][b])}
    assert names[a] == '(1,1,0)' and names[b] == '(1,-1,0)' and p[a][b] == 0 and gram[a, b] == 0
    arbitrary = [(names[i], names[j]) for i in range(4) for j in range(4) if p[i][j] == 0]
    # support game: win iff p(a,b) > 0; quantum wins w.p. 1; classical winners exist (no PT)
    win = [[p[i][j] != 0 for j in range(4)] for i in range(4)]
    q_win = sp.simplify(sum(p[i][j] for i in range(4) for j in range(4) if win[i][j]))
    classical_winners = [(names[i], names[j]) for i in range(4) for j in range(4) if win[i][j]]
    assert q_win == 1
    res['part3'] = {
        'naive_rules_over_all_orderings': naive_stats,
        'claim_instance': spec,
        'arbitrary_tied_choices_with_zero_probability': arbitrary,
        'support_game_quantum_win_probability': str(q_win),
        'support_game_naive_strategy_wins': bool(win[a][b]),
        'support_game_number_of_winning_deterministic_strategies': len(classical_winners),
    }

    # ---------------- Part 4: functional tie-break, exhaustive for this frame ----------------
    us = []
    for v in V:
        u = sp.Matrix([sp.simplify(v[1] / v[0]), sp.simplify(v[2] / v[0])])
        assert sp.simplify((H(u) * u)[0]) == 1
        us.append(u)
    wmean = sp.zeros(2, 1)
    for v, u in zip(V, us):
        wmean += sp.simplify(abs(v[0]) ** 2) * u
    assert wmean.applyfunc(sp.simplify) == sp.zeros(2, 1)

    def f_val(coef, u):
        a_, b_, c_, d_ = coef
        return sp.simplify(a_ * sp.re(u[0]) + b_ * sp.im(u[0]) + c_ * sp.re(u[1]) + d_ * sp.im(u[1]))

    grid_ac = [sp.Integer(-7), sp.Rational(-1, 3), sp.Integer(-1), sp.Integer(0),
               sp.Integer(1), sp.Rational(1, 3), sp.Integer(7)]
    grid_bd = [sp.Integer(-2), sp.Integer(0), sp.Integer(5)]
    n_adm, n_inadm, n_fail, eligible_sets = 0, 0, 0, set()
    for coef in itertools.product(grid_ac, grid_bd, grid_ac, grid_bd):
        vals = [f_val(coef, u) for u in us]
        if any(x == 0 for x in vals):
            n_inadm += 1
            continue
        n_adm += 1
        E = [k for k in range(4) if vals[k] > 0]
        assert E, 'mean-zero argument violated'
        eligible_sets.add(tuple(names[k] for k in E))
        # any number of copies at either party, any order, any eligible choice:
        # every selected pair lies in E x E (identical picks included)
        for i in E:
            for j in E:
                if p[i][j] == 0 or gram[i, j] == 0:
                    n_fail += 1
    res['part4'] = {
        'transverse_vectors_u': [[str(x) for x in u] for u in us],
        'weighted_mean_of_u_is_zero': True,
        'functionals_tested': n_adm + n_inadm,
        'admissible': n_adm,
        'inadmissible_(zero_on_some_u)': n_inadm,
        'eligible_sets_seen': sorted(eligible_sets),
        'orthogonal_or_zero_probability_pairs_within_eligible_sets': n_fail,
        'note': 'f(u)=a Re u1+b Im u1+c Re u2+d Im u2; on this frame f takes values +-a, +-c, so '
                'admissible iff a,c != 0 and the eligible set is {(1,sgn a,0),(1,0,sgn c)}/sqrt2; '
                'the 4 sign classes are all covered, so the check is exhaustive for this frame.',
    }
    assert n_fail == 0 and len(eligible_sets) == 4

    # ---------------- Part 5: general identities ----------------
    x1, y1, x2, y2, X1, Y1, X2, Y2 = sp.symbols('x1 y1 x2 y2 X1 Y1 X2 Y2', real=True)
    u = sp.Matrix([x1 + I * y1, x2 + I * y2])
    w = sp.Matrix([X1 + I * Y1, X2 + I * Y2])
    lhs = sp.expand((H(u + w) * (u + w))[0])
    rhs = sp.expand((H(u) * u)[0] + (H(w) * w)[0] + 2 * sp.re(sp.expand((H(u) * w)[0])))
    id1 = is_zero(lhs - rhs)
    t1r, t1i, t2r, t2i = sp.symbols('t1r t1i t2r t2i', real=True)
    t1, t2 = t1r + I * t1i, t2r + I * t2i
    v1 = t1 * sp.Matrix([1, u[0], u[1]])
    v2 = t2 * sp.Matrix([1, w[0], w[1]])
    id2 = is_zero((H(v1) * v2)[0] - sp.conjugate(t1) * t2 * (1 + (H(u) * w)[0]))
    # off-diagonal (1,j) entries of sum_k v_k v_k^dag equal sum_k |t_k|^2 conj(u_k,j) (K = 3)
    syms = sp.symbols('a0:18', real=True)
    vs, ts, uu = [], [], []
    for k in range(3):
        ar = syms[6 * k:6 * k + 6]
        tk = ar[0] + I * ar[1]
        uk = sp.Matrix([ar[2] + I * ar[3], ar[4] + I * ar[5]])
        vs.append(tk * sp.Matrix([1, uk[0], uk[1]]))
        ts.append(tk)
        uu.append(uk)
    Ssym = sp.zeros(3)
    for v in vs:
        Ssym += v * H(v)
    id3 = all(is_zero(Ssym[0, j + 1] - sum(sp.expand(ts[k] * sp.conjugate(ts[k])) * sp.conjugate(uu[k][j])
                                           for k in range(3))) for j in range(2))
    assert id1 and id2 and id3
    res['part5'] = {
        'identity_|u+w|^2=|u|^2+|w|^2+2Re(u^dag w)': id1,
        'identity_v^dag v_prime=conj(t)t_prime(1+u^dag u_prime)': id2,
        'identity_offdiag_of_frame_operator=sum|t_k|^2 conj(u_k)': id3,
        'consequence': 'tied v=t(1,u), v\'=t\'(1,u\') with |u|=|u\'|=1, t,t\' != 0 are orthogonal iff '
                       '1+u^dag u\'=0, which forces Re(u^dag u\')=-1, so |u+u\'|^2=0, i.e. u\'=-u, hence '
                       'f(u\')=-f(u); two selections with f>0 can never be orthogonal. A diagonal frame '
                       'operator makes sum|t_k|^2 u_k = 0, so every tied frame has some u with f(u)>0.',
    }
    # ---------------- Part 6: negative controls ----------------
    neg = {}
    # (a) the zero test is not vacuous: a wrong sign in the identity is detected
    neg['wrong_identity_1_minus_detected'] = not is_zero(
        (H(v1) * v2)[0] - sp.conjugate(t1) * t2 * (1 - (H(u) * w)[0]))
    # (b) same ordering in both copies -> naive picks coincide -> positive probability
    a0, b0 = first_max_c((0, 1, 2, 3)), first_max_c((0, 1, 2, 3))
    neg['same_order_naive_probability'] = str(p[a0][b0])
    # (c) admissibility matters: f = Re u2 (a = 0) vanishes on (+-1,0); the weak rule f >= 0
    #     then allows (1,1,0) and (1,-1,0) together -> an orthogonal pair is possible
    coef0 = (0, 0, 1, 0)
    vals0 = [f_val(coef0, u_) for u_ in us]
    weak = [k for k in range(4) if vals0[k] >= 0]
    neg['a_zero_functional_values'] = [str(x) for x in vals0]
    neg['weak_rule_eligible'] = [names[k] for k in weak]
    neg['weak_rule_admits_orthogonal_pair'] = any(p[i][j] == 0 for i in weak for j in weak)
    # (d) Born table is sensitive: perturbing Bob's state amplitudes breaks the zero
    s_bad = [sp.Integer(3) / sp.sqrt(11), 1 / sp.sqrt(11), 1 / sp.sqrt(11)]
    psi_bad = sp.zeros(9, 1)
    for i in range(3):
        psi_bad[i * 3 + i, 0] = s_bad[i]
    neg['naive_pair_probability_if_state_were_(3,1,1)/sqrt11_with_same_POVMs'] = str(
        sp.nsimplify(sp.simplify((H(psi_bad) * kron(A[0], B[1]) * psi_bad)[0])))
    assert neg['wrong_identity_1_minus_detected']
    assert p[a0][b0] != 0
    assert neg['weak_rule_admits_orthogonal_pair']
    assert sp.sympify(neg['naive_pair_probability_if_state_were_(3,1,1)/sqrt11_with_same_POVMs']) != 0
    res['part6_negative_controls'] = neg

    res['seconds'] = round(time.time() - t0, 2)
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    with open(os.path.join(HERE, 'results', 'c8_exact.json'), 'w') as fh:
        json.dump(res, fh, indent=1)
    print(json.dumps(res, indent=1))
    print('ALL EXACT ASSERTIONS PASSED')


if __name__ == '__main__':
    main()
