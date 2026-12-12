#!/usr/bin/env python3
"""Build exact zero-float algebraic certificates for PC-1816 Round 10 Line 4.

Constructs exact representations over Q(sqrt(-3)) and Q(sqrt(2)) for:
  - 4 exact zero-error games (positive controls):
      Cabello 5x9, F7 7x7, Peres-33 7x7, Titov 4x12
  - 10 exact non-game / classical counterexamples (negative controls):
      Drop-1-Bob truncations (5x8, F7 7x6, Peres-33 7x6, Titov 4x11),
      product state |00>, maximally mixed state I_9/9,
      exact rational perturbation of Cabello 5x9 (Pythagorean rotation t=1/1000),
      and exact Collapsed-Basis Symmetry Traps for 5x9, 7x7, 4x12.

Writes certs/exact_controls_r10.json (pure integer/rational JSON, zero floats).
"""

import json
import os
import sys
from fractions import Fraction
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))


# ==================== Exact Number Fields ====================
# Field Q(sqrt(-3)): (a, b) = a + b*sqrt(-3), a, b in Fraction
def c3_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def c3_sub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def c3_mul(u, v):
    return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def c3_conj(u):
    return (u[0], -u[1])


def c3_abs2(u):
    return u[0] * u[0] + 3 * u[1] * u[1]


def c3_scale(u, r):
    return (u[0] * r, u[1] * r)


# Ordered real field Q(sqrt(2)): (a, b) = a + b*sqrt(2), a, b in Fraction
def q2_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def q2_sub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def q2_mul(u, v):
    return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def q2_inv(u):
    den = u[0] * u[0] - 2 * u[1] * u[1]
    assert den != 0, "division by zero in Q(sqrt(2))"
    return (u[0] / den, -u[1] / den)


def q2_div(u, v):
    return q2_mul(u, q2_inv(v))


def q2_cmp(u, v):
    a, b = u[0] - v[0], u[1] - v[1]
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    lhs = a * a
    rhs = 2 * b * b
    if a > 0:
        return 1 if lhs > rhs else -1
    return 1 if rhs > lhs else -1


def q2_is_zero(u):
    return u[0] == 0 and u[1] == 0


def q2_is_pos(u):
    return q2_cmp(u, (Fraction(0), Fraction(0))) > 0


def frac_enc(f):
    return [f.numerator, f.denominator]


def q2_enc(u):
    return [frac_enc(u[0]), frac_enc(u[1])]


def c3_enc(u):
    return [frac_enc(u[0]), frac_enc(u[1])]


# ==================== Exact Game & Loss Evaluators ====================
def build_prob_table_c3(alice, bob, state_kind="phi3"):
    """Compute exact P(a,b|x,y) in Fraction for Q(sqrt(-3)) vectors with rational weights.
    alice[x] = list of (w_a, vec_a) where sum_a w_a |v><v| = I_3.
    bob[y]   = list of (w_b, vec_b) where sum_b w_b |v><v| = I_3.
    """
    m, n = len(alice), len(bob)
    # Check exact completeness
    for label, sets in (("alice", alice), ("bob", bob)):
        for idx, povm in enumerate(sets):
            for i in range(3):
                for j in range(3):
                    s = (Fraction(0), Fraction(0))
                    for w, v in povm:
                        assert w > 0, f"{label}[{idx}] nonpositive weight"
                        s = c3_add(s, c3_scale(c3_mul(v[i], c3_conj(v[j])), w))
                    tgt = (Fraction(1 if i == j else 0), Fraction(0))
                    assert s == tgt, f"{label}[{idx}] completeness failed at ({i},{j}): {s}"

    P = []
    for x in range(m):
        Px = []
        for a, (wa, ua) in enumerate(alice[x]):
            Pxa = []
            for y in range(n):
                Pxay = []
                for b, (wb, vb) in enumerate(bob[y]):
                    if state_kind == "phi3":
                        dot = (Fraction(0), Fraction(0))
                        for i in range(3):
                            dot = c3_add(dot, c3_mul(c3_conj(ua[i]), vb[i]))
                        prob = Fraction(1, 3) * wa * wb * c3_abs2(dot)
                    elif state_kind == "product_00":
                        prob = wa * wb * c3_abs2(ua[0]) * c3_abs2(vb[0])
                    elif state_kind == "mixed_I9":
                        na = sum((c3_abs2(ua[i]) for i in range(3)), Fraction(0))
                        nb = sum((c3_abs2(vb[i]) for i in range(3)), Fraction(0))
                        prob = Fraction(1, 9) * wa * wb * na * nb
                    else:
                        raise ValueError(state_kind)
                    assert prob >= 0
                    Pxay.append(prob)
                Pxa.append(Pxay)
            Px.append(Pxa)
        P.append(Px)

    # Exact normalization sum_{a,b} P(a,b|x,y) == 1
    for x in range(m):
        for y in range(n):
            tot = Fraction(0)
            for a in range(len(alice[x])):
                for b in range(len(bob[y])):
                    tot += P[x][a][y][b]
            assert tot == Fraction(1), f"P normalization failed at ({x},{y}): {tot}"
    return P


def build_prob_table_q2(alice, bob):
    """Compute exact P(a,b|x,y) in Q(sqrt(2)) for real Q(sqrt(2)) vectors at |Phi_3>."""
    Z = (Fraction(0), Fraction(0))
    ONE = (Fraction(1), Fraction(0))
    m, n = len(alice), len(bob)
    for label, sets in (("alice", alice), ("bob", bob)):
        for idx, povm in enumerate(sets):
            for i in range(3):
                for j in range(3):
                    s = Z
                    for w, v in povm:
                        assert w > 0
                        term = q2_mul(v[i], v[j])
                        s = q2_add(s, (term[0] * w, term[1] * w))
                    tgt = ONE if i == j else Z
                    assert s == tgt, f"{label}[{idx}] completeness failed at ({i},{j}): {s}"

    P = []
    for x in range(m):
        Px = []
        for a, (wa, ua) in enumerate(alice[x]):
            Pxa = []
            for y in range(n):
                Pxay = []
                for b, (wb, vb) in enumerate(bob[y]):
                    dot = Z
                    for i in range(3):
                        dot = q2_add(dot, q2_mul(ua[i], vb[i]))
                    sq = q2_mul(dot, dot)
                    c = Fraction(1, 3) * wa * wb
                    prob = (sq[0] * c, sq[1] * c)
                    assert q2_cmp(prob, Z) >= 0
                    Pxay.append(prob)
                Pxa.append(Pxay)
            Px.append(Pxa)
        P.append(Px)

    for x in range(m):
        for y in range(n):
            tot = Z
            for a in range(len(alice[x])):
                for b in range(len(bob[y])):
                    tot = q2_add(tot, P[x][a][y][b])
            assert tot == ONE, f"P normalization failed at ({x},{y}): {tot}"
    return P


def eval_exact_losses_frac(P, compute_poly=True):
    """Exact zero-float evaluation of L_minmax_sum, L_minmax_max, L_harm(1,1,1), L_poly
    and explicit optimal classical witness (f*, g*) for Fraction table P."""
    m = len(P)
    n = len(P[0][0])
    kA = [len(P[x]) for x in range(m)]
    kB = [len(P[0][0][y]) for y in range(n)]

    L_mm_sum = Fraction(0)
    L_mm_max = Fraction(0)
    L_harm = Fraction(0)
    L_poly = Fraction(0)
    uncov = 0
    best_f = None
    best_g = None
    bob_kills = [0] * n
    drop1_uncov = [0] * n

    for f in product(*[range(k) for k in kA]):
        w_mm = None
        w_harm_inv = Fraction(0)
        w_harm_zero = False
        w_poly = Fraction(1)
        g_for_f = []
        y_kills = []

        for y in range(n):
            kb = kB[y]
            my_mm = Fraction(0)
            best_b = 0
            my_harm = Fraction(0)
            my_poly = Fraction(0)

            for b in range(kb):
                vals = [P[x][f[x]][y][b] for x in range(m)]
                mn = min(vals)
                if mn > my_mm:
                    my_mm = mn
                    best_b = b
                if mn > 0:
                    inv_sum = sum((Fraction(1) / v for v in vals), Fraction(0))
                    my_harm += Fraction(m) / inv_sum
                if compute_poly and mn > 0:
                    pr = Fraction(1)
                    for v in vals:
                        pr *= v
                    my_poly += pr

            my_harm /= Fraction(kb)
            g_for_f.append(best_b)
            if my_mm == 0:
                bob_kills[y] += 1
                y_kills.append(y)
            if w_mm is None or my_mm < w_mm:
                w_mm = my_mm
            if my_harm == 0:
                w_harm_zero = True
            elif not w_harm_zero:
                w_harm_inv += Fraction(1) / my_harm
            if compute_poly:
                w_poly *= my_poly

        if len(y_kills) == 1:
            drop1_uncov[y_kills[0]] += 1
        if w_mm > 0:
            uncov += 1
            L_mm_sum += w_mm
            if w_mm > L_mm_max:
                L_mm_max = w_mm
                best_f = list(f)
                best_g = list(g_for_f)
        if not w_harm_zero:
            L_harm += Fraction(n) / w_harm_inv
        if compute_poly:
            L_poly += w_poly

    # Verify Theorem Z2 exact bi-Lipschitz sandwich & exact minimax identity
    kb_max = max(kB)
    assert L_mm_sum <= kb_max * L_harm, "Lower bi-Lipschitz failed"
    assert L_harm <= m * n * L_mm_sum, "Upper bi-Lipschitz failed"
    if uncov == 0:
        assert L_mm_sum == 0 and L_mm_max == 0 and L_harm == 0 and (not compute_poly or L_poly == 0)
    else:
        assert L_mm_sum > 0 and L_mm_max > 0 and L_harm > 0 and (not compute_poly or L_poly > 0)
        witness_min = min(P[x][best_f[x]][y][best_g[y]] for x in range(m) for y in range(n))
        assert witness_min == L_mm_max, f"Minimax identity failed: {witness_min} != {L_mm_max}"

    return {
        "m": m, "n": n, "kA": kA, "kB": kB,
        "n_words": len(list(product(*[range(k) for k in kA]))),
        "uncovered_words": uncov,
        "L_minmax_sum": frac_enc(L_mm_sum),
        "L_minmax_max": frac_enc(L_mm_max),
        "L_harm_111": frac_enc(L_harm),
        "L_poly_is_zero": (L_poly == 0) if compute_poly else None,
        "L_poly_positive": (L_poly > 0) if compute_poly else None,
        "L_poly_bits": (L_poly.numerator.bit_length(), L_poly.denominator.bit_length()) if compute_poly else None,
        "bob_kills": bob_kills,
        "drop1_uncov": drop1_uncov,
        "witness_f": best_f,
        "witness_g": best_g,
    }


def eval_exact_losses_q2(P, compute_poly=True):
    """Exact zero-float evaluation over ordered field Q(sqrt(2))."""
    Z = (Fraction(0), Fraction(0))
    ONE = (Fraction(1), Fraction(0))
    m = len(P)
    n = len(P[0][0])
    kA = [len(P[x]) for x in range(m)]
    kB = [len(P[0][0][y]) for y in range(n)]

    L_mm_sum = Z
    L_mm_max = Z
    L_harm = Z
    L_poly = Z
    uncov = 0
    best_f = None
    best_g = None
    bob_kills = [0] * n
    drop1_uncov = [0] * n

    for f in product(*[range(k) for k in kA]):
        w_mm = None
        w_harm_inv = Z
        w_harm_zero = False
        w_poly = ONE
        g_for_f = []
        y_kills = []

        for y in range(n):
            kb = kB[y]
            my_mm = Z
            best_b = 0
            my_harm = Z
            my_poly = Z

            for b in range(kb):
                vals = [P[x][f[x]][y][b] for x in range(m)]
                mn = vals[0]
                for v in vals[1:]:
                    if q2_cmp(v, mn) < 0:
                        mn = v
                if q2_cmp(mn, my_mm) > 0:
                    my_mm = mn
                    best_b = b
                if q2_is_pos(mn):
                    inv_sum = Z
                    for v in vals:
                        inv_sum = q2_add(inv_sum, q2_inv(v))
                    h = q2_div((Fraction(m), Fraction(0)), inv_sum)
                    my_harm = q2_add(my_harm, h)
                if compute_poly and q2_is_pos(mn):
                    pr = ONE
                    for v in vals:
                        pr = q2_mul(pr, v)
                    my_poly = q2_add(my_poly, pr)

            my_harm = (my_harm[0] / kb, my_harm[1] / kb)
            g_for_f.append(best_b)
            if q2_is_zero(my_mm):
                bob_kills[y] += 1
                y_kills.append(y)
            if w_mm is None or q2_cmp(my_mm, w_mm) < 0:
                w_mm = my_mm
            if q2_is_zero(my_harm):
                w_harm_zero = True
            elif not w_harm_zero:
                w_harm_inv = q2_add(w_harm_inv, q2_inv(my_harm))
            if compute_poly:
                w_poly = q2_mul(w_poly, my_poly)

        if len(y_kills) == 1:
            drop1_uncov[y_kills[0]] += 1
        if q2_is_pos(w_mm):
            uncov += 1
            L_mm_sum = q2_add(L_mm_sum, w_mm)
            if q2_cmp(w_mm, L_mm_max) > 0:
                L_mm_max = w_mm
                best_f = list(f)
                best_g = list(g_for_f)
        if not w_harm_zero:
            L_harm = q2_add(L_harm, q2_div((Fraction(n), Fraction(0)), w_harm_inv))
        if compute_poly:
            L_poly = q2_add(L_poly, w_poly)

    kb_max = max(kB)
    assert q2_cmp(L_mm_sum, (L_harm[0] * kb_max, L_harm[1] * kb_max)) <= 0
    assert q2_cmp(L_harm, (L_mm_sum[0] * (m * n), L_mm_sum[1] * (m * n))) <= 0
    if uncov == 0:
        assert q2_is_zero(L_mm_sum) and q2_is_zero(L_mm_max) and q2_is_zero(L_harm) and (not compute_poly or q2_is_zero(L_poly))
    else:
        assert q2_is_pos(L_mm_sum) and q2_is_pos(L_mm_max) and q2_is_pos(L_harm) and (not compute_poly or q2_is_pos(L_poly))
        wmin = None
        for x in range(m):
            for y in range(n):
                v = P[x][best_f[x]][y][best_g[y]]
                if wmin is None or q2_cmp(v, wmin) < 0:
                    wmin = v
        assert wmin == L_mm_max

    return {
        "m": m, "n": n, "kA": kA, "kB": kB,
        "n_words": len(list(product(*[range(k) for k in kA]))),
        "uncovered_words": uncov,
        "L_minmax_sum_q2": q2_enc(L_mm_sum),
        "L_minmax_max_q2": q2_enc(L_mm_max),
        "L_harm_111_q2": q2_enc(L_harm),
        "L_poly_is_zero": q2_is_zero(L_poly) if compute_poly else None,
        "L_poly_positive": q2_is_pos(L_poly) if compute_poly else None,
        "bob_kills": bob_kills,
        "drop1_uncov": drop1_uncov,
        "witness_f": best_f,
        "witness_g": best_g,
    }


# ==================== Exact Game Constructors ====================
ZERO3 = (Fraction(0), Fraction(0))
ONE3 = (Fraction(1), Fraction(0))
OM = (Fraction(-1, 2), Fraction(1, 2))      # omega = (-1 + sqrt(-3))/2
OM2 = (Fraction(-1, 2), Fraction(-1, 2))    # omega^2
Z6 = [
    ONE3,
    (Fraction(1, 2), Fraction(1, 2)),       # zeta
    OM,                                     # zeta^2 = omega
    (Fraction(-1), Fraction(0)),            # zeta^3 = -1
    OM2,                                    # zeta^4 = omega^2
    (Fraction(1, 2), Fraction(-1, 2)),      # zeta^5
]


def make_cabello_5x9():
    F = [
        [ONE3, ONE3, ONE3],
        [ONE3, OM, OM2],
        [ONE3, OM2, OM],
    ]
    signs = [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]
    alice = [
        [(Fraction(1), [ONE3, ZERO3, ZERO3]),
         (Fraction(1), [ZERO3, ONE3, ZERO3]),
         (Fraction(1), [ZERO3, ZERO3, ONE3])]
    ]
    for s in signs:
        basis = []
        for col in range(3):
            v = [c3_scale(F[row][col], Fraction(s[row])) for row in range(3)]
            basis.append((Fraction(1, 3), v))
        alice.append(basis)

    bob = []
    for w in (ONE3, OM, OM2):
        nw = c3_scale(w, Fraction(-1))
        bob.append([
            (Fraction(1), [ONE3, ZERO3, ZERO3]),
            (Fraction(1, 2), [ZERO3, ONE3, w]),
            (Fraction(1, 2), [ZERO3, ONE3, nw]),
        ])
        bob.append([
            (Fraction(1), [ZERO3, ONE3, ZERO3]),
            (Fraction(1, 2), [ONE3, ZERO3, w]),
            (Fraction(1, 2), [ONE3, ZERO3, nw]),
        ])
        bob.append([
            (Fraction(1), [ZERO3, ZERO3, ONE3]),
            (Fraction(1, 2), [ONE3, w, ZERO3]),
            (Fraction(1, 2), [ONE3, nw, ZERO3]),
        ])
    return alice, bob


def make_f7_7x7():
    alice = [
        [(Fraction(1), [ONE3, ZERO3, ZERO3]),
         (Fraction(1), [ZERO3, ONE3, ZERO3]),
         (Fraction(1), [ZERO3, ZERO3, ONE3])]
    ]
    for b in range(6):
        basis = []
        for k in range(3):
            v = [ONE3, Z6[(2 * k) % 6], Z6[(b + 4 * k) % 6]]
            basis.append((Fraction(1, 3), v))
        alice.append(basis)

    bob = [[
        (Fraction(1), [ZERO3, ZERO3, ONE3]),
        (Fraction(1, 3), [ONE3, c3_scale(ONE3, Fraction(-1)), ZERO3]),
        (Fraction(1, 3), [ONE3, c3_scale(OM, Fraction(-1)), ZERO3]),
        (Fraction(1, 3), [ONE3, c3_scale(OM2, Fraction(-1)), ZERO3]),
    ]]
    for c in range(3):
        zc = Z6[c]
        nzc = c3_scale(zc, Fraction(-1))
        bob.append([
            (Fraction(1), [ONE3, ZERO3, ZERO3]),
            (Fraction(1, 2), [ZERO3, ONE3, zc]),
            (Fraction(1, 2), [ZERO3, ONE3, nzc]),
        ])
    for c in range(3):
        zc = Z6[c]
        nzc = c3_scale(zc, Fraction(-1))
        bob.append([
            (Fraction(1), [ZERO3, ONE3, ZERO3]),
            (Fraction(1, 2), [ONE3, ZERO3, zc]),
            (Fraction(1, 2), [ONE3, ZERO3, nzc]),
        ])
    return alice, bob


def make_peres33_7x7():
    Z = (Fraction(0), Fraction(0))
    O = (Fraction(1), Fraction(0))
    M = (Fraction(-1), Fraction(0))
    R = (Fraction(0), Fraction(1))
    MR = (Fraction(0), Fraction(-1))
    alice = [
        [(Fraction(1), [O, Z, Z]), (Fraction(1), [Z, O, Z]), (Fraction(1), [Z, Z, O])],
        [(Fraction(1, 2), [O, O, Z]), (Fraction(1, 4), [O, M, R]), (Fraction(1, 4), [O, M, MR])],
        [(Fraction(1, 2), [O, M, Z]), (Fraction(1, 4), [O, O, R]), (Fraction(1, 4), [O, O, MR])],
        [(Fraction(1, 2), [O, Z, O]), (Fraction(1, 4), [O, R, M]), (Fraction(1, 4), [O, MR, M])],
        [(Fraction(1, 2), [O, Z, M]), (Fraction(1, 4), [O, R, O]), (Fraction(1, 4), [O, MR, O])],
        [(Fraction(1, 2), [Z, O, O]), (Fraction(1, 4), [R, O, M]), (Fraction(1, 4), [MR, O, M])],
        [(Fraction(1, 2), [Z, O, M]), (Fraction(1, 4), [R, O, O]), (Fraction(1, 4), [MR, O, O])],
    ]
    bob = [
        [(Fraction(1), [O, Z, Z]), (Fraction(1, 3), [Z, O, R]), (Fraction(1, 3), [Z, R, M])],
        [(Fraction(1), [O, Z, Z]), (Fraction(1, 3), [Z, O, MR]), (Fraction(1, 3), [Z, R, O])],
        [(Fraction(1), [Z, O, Z]), (Fraction(1, 3), [O, Z, R]), (Fraction(1, 3), [R, Z, M])],
        [(Fraction(1), [Z, O, Z]), (Fraction(1, 3), [O, Z, MR]), (Fraction(1, 3), [R, Z, O])],
        [(Fraction(1), [Z, Z, O]), (Fraction(1, 3), [O, R, Z]), (Fraction(1, 3), [R, M, Z])],
        [(Fraction(1), [Z, Z, O]), (Fraction(1, 3), [O, MR, Z]), (Fraction(1, 3), [R, O, Z])],
        [(Fraction(1, 4), [O, O, O]), (Fraction(1, 4), [O, O, M]),
         (Fraction(1, 4), [O, M, O]), (Fraction(1, 4), [O, M, M])],
    ]
    return alice, bob


def make_titov_4x12():
    roots = [ONE3, OM, OM2]
    alice = [
        [(Fraction(1), [ONE3, ZERO3, ZERO3]),
         (Fraction(1), [ZERO3, ONE3, ZERO3]),
         (Fraction(1), [ZERO3, ZERO3, ONE3])]
    ]
    lines = [
        (Fraction(1), [ONE3, ZERO3, ZERO3]),
        (Fraction(1), [ZERO3, ONE3, ZERO3]),
        (Fraction(1), [ZERO3, ZERO3, ONE3]),
    ]
    for b in range(3):
        basis = []
        for j in range(3):
            v = [ONE3, roots[j], roots[(b - j) % 3]]
            basis.append((Fraction(1, 3), v))
            lines.append((Fraction(1, 3), v))
        alice.append(basis)

    pts = []
    for i in range(3):
        for j in range(i + 1, 3):
            for ph in roots:
                v = [ZERO3, ZERO3, ZERO3]
                v[i] = ONE3
                v[j] = c3_scale(ph, Fraction(-1))
                pts.append(v)

    bob = []
    for w_l, lv in lines:
        inc = []
        for pv in pts:
            dot = ZERO3
            for r in range(3):
                dot = c3_add(dot, c3_mul(c3_conj(lv[r]), pv[r]))
            if dot == ZERO3:
                inc.append(pv)
        assert len(inc) == 3
        povm = [(w_l, lv)] + [(Fraction(1, 3), pv) for pv in inc]
        bob.append(povm)
    return alice, bob


def make_collapsed_trap(m, n, use_4out_bob=False):
    std = [
        (Fraction(1), [ONE3, ZERO3, ZERO3]),
        (Fraction(1), [ZERO3, ONE3, ZERO3]),
        (Fraction(1), [ZERO3, ZERO3, ONE3]),
    ]
    F3 = [
        (Fraction(1, 3), [ONE3, ONE3, ONE3]),
        (Fraction(1, 3), [ONE3, OM, OM2]),
        (Fraction(1, 3), [ONE3, OM2, OM]),
    ]
    tet = [
        (Fraction(1, 4), [ONE3, ONE3, ONE3]),
        (Fraction(1, 4), [ONE3, ONE3, c3_scale(ONE3, Fraction(-1))]),
        (Fraction(1, 4), [ONE3, c3_scale(ONE3, Fraction(-1)), ONE3]),
        (Fraction(1, 4), [ONE3, c3_scale(ONE3, Fraction(-1)), c3_scale(ONE3, Fraction(-1))]),
    ]
    alice = [std for _ in range(m)]
    if use_4out_bob:
        # 4-outcome splitting of I_3: e_0 (wt 1), e_1 (wt 1), e_2 (wt 1/2), e_2 (wt 1/2)
        std4 = [
            (Fraction(1), [ONE3, ZERO3, ZERO3]),
            (Fraction(1), [ZERO3, ONE3, ZERO3]),
            (Fraction(1, 2), [ZERO3, ZERO3, ONE3]),
            (Fraction(1, 2), [ZERO3, ZERO3, ONE3]),
        ]
        bob = [std4] + [tet for _ in range(n - 1)]
    else:
        bob = [std] + [F3 for _ in range(n - 1)]
    return alice, bob


def encode_povms_c3(sets):
    return [
        [{"w": frac_enc(w), "v": [c3_enc(c) for c in v]} for w, v in povm]
        for povm in sets
    ]


def encode_povms_q2(sets):
    return [
        [{"w": frac_enc(w), "v": [q2_enc(c) for c in v]} for w, v in povm]
        for povm in sets
    ]


def main():
    print("Building exact zero-float control certificates...")
    cab_A, cab_B = make_cabello_5x9()
    f7_A, f7_B = make_f7_7x7()
    p33_A, p33_B = make_peres33_7x7()
    tit_A, tit_B = make_titov_4x12()

    # Exact rational perturbation of Cabello 5x9: rotate Alice basis 1 in (0,1) plane
    # by exact orthogonal rotation c=(1-t^2)/(1+t^2), s=2t/(1+t^2), t=1/1000
    t = Fraction(1, 1000)
    cc = (1 - t * t) / (1 + t * t)
    ss = (2 * t) / (1 + t * t)
    assert cc * cc + ss * ss == 1
    cab_A_rot = [list(b) for b in cab_A]
    rot_b1 = []
    for w, v in cab_A[1]:
        v0 = c3_add(c3_scale(v[0], cc), c3_scale(v[1], ss))
        v1 = c3_sub(c3_scale(v[1], cc), c3_scale(v[0], ss))
        rot_b1.append((w, [v0, v1, v[2]]))
    cab_A_rot[1] = rot_b1

    trap59_A, trap59_B = make_collapsed_trap(5, 9, use_4out_bob=False)
    trap77_A, trap77_B = make_collapsed_trap(7, 7, use_4out_bob=True)
    trap412_A, trap412_B = make_collapsed_trap(4, 12, use_4out_bob=True)

    pos_specs = [
        ("cabello_5x9", "Q(sqrt(-3))", "phi3", cab_A, cab_B),
        ("f7_7x7",      "Q(sqrt(-3))", "phi3", f7_A,  f7_B),
        ("peres33_7x7", "Q(sqrt(2))",  "phi3", p33_A, p33_B),
        ("titov_4x12",  "Q(sqrt(-3))", "phi3", tit_A, tit_B),
    ]
    neg_specs = [
        ("cabello_5x8_drop1",      "Q(sqrt(-3))", "phi3",       cab_A,     cab_B[:-1], True),
        ("f7_7x6_drop1_trine",     "Q(sqrt(-3))", "phi3",       f7_A,      f7_B[1:],   True),
        ("peres33_7x6_drop1_tet",  "Q(sqrt(2))",  "phi3",       p33_A,     p33_B[:-1], True),
        ("titov_4x11_drop1",       "Q(sqrt(-3))", "phi3",       tit_A,     tit_B[:-1], True),
        ("cabello_5x9_product_00", "Q(sqrt(-3))", "product_00", cab_A,     cab_B,      True),
        ("cabello_5x9_mixed_I9",   "Q(sqrt(-3))", "mixed_I9",   cab_A,     cab_B,      True),
        ("cabello_5x9_rot_1e3",    "Q(sqrt(-3))", "phi3",       cab_A_rot, cab_B,      True),
        ("collapsed_trap_5x9",     "Q(sqrt(-3))", "phi3",       trap59_A,  trap59_B,   True),
        ("collapsed_trap_7x7",     "Q(sqrt(-3))", "phi3",       trap77_A,  trap77_B,   True),
        ("collapsed_trap_4x12",    "Q(sqrt(-3))", "phi3",       trap412_A, trap412_B,  True),
    ]

    out = {
        "kind": "pattern_free_exact_controls_r10",
        "positive_controls": {},
        "negative_controls": {},
    }

    for name, field, st, A, B in pos_specs:
        if field == "Q(sqrt(-3))":
            P = build_prob_table_c3(A, B, st)
            ev = eval_exact_losses_frac(P, compute_poly=True)
            a_enc, b_enc = encode_povms_c3(A), encode_povms_c3(B)
        else:
            P = build_prob_table_q2(A, B)
            ev = eval_exact_losses_q2(P, compute_poly=True)
            a_enc, b_enc = encode_povms_q2(A), encode_povms_q2(B)
        assert ev["uncovered_words"] == 0, f"{name} has uncovered words!"
        print(f"  [POS] {name:24s} ({field:11s}): words={ev['n_words']:4d} uncov={ev['uncovered_words']} drop1={ev['drop1_uncov']}")
        out["positive_controls"][name] = {
            "field": field, "state": st, "alice": a_enc, "bob": b_enc, "expected": ev
        }

    for name, field, st, A, B, do_poly in neg_specs:
        if field == "Q(sqrt(-3))":
            P = build_prob_table_c3(A, B, st)
            ev = eval_exact_losses_frac(P, compute_poly=do_poly)
            a_enc, b_enc = encode_povms_c3(A), encode_povms_c3(B)
        else:
            P = build_prob_table_q2(A, B)
            ev = eval_exact_losses_q2(P, compute_poly=do_poly)
            a_enc, b_enc = encode_povms_q2(A), encode_povms_q2(B)
        assert ev["uncovered_words"] > 0, f"{name} unexpectedly had 0 uncovered words!"
        mm_s = ev.get("L_minmax_sum") or ev.get("L_minmax_sum_q2")
        mm_m = ev.get("L_minmax_max") or ev.get("L_minmax_max_q2")
        print(f"  [NEG] {name:24s} ({field:11s}): uncov={ev['uncovered_words']:4d}/{ev['n_words']:4d} L_sum={mm_s} L_max={mm_m} poly_pos={ev['L_poly_positive']}")
        out["negative_controls"][name] = {
            "field": field, "state": st, "alice": a_enc, "bob": b_enc, "expected": ev
        }

    out_path = os.path.join(HERE, "certs", "exact_controls_r10.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, separators=(",", ":"))
    print(f"Wrote {out_path} ({os.path.getsize(out_path)} bytes)")


if __name__ == "__main__":
    main()
