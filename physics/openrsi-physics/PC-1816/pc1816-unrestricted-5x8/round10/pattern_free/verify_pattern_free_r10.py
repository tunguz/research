#!/usr/bin/env python3
"""Standalone exact zero-float verifier for PC-1816 Round 10 Line 4 (pattern_free).

Runs sandboxed on stock /usr/bin/python3 -B (Python 3.9+, stdlib only, zero shared
imports, assertions enabled, zero float literals / float() calls in code).

Verifies:
  1. Exact zero-iff-game equivalence (Thms Z1-Z2) on 4 positive game controls
     (Cabello 5x9, F7 7x7, Peres-33 7x7, Titov 4x12) over exact Q(sqrt(-3)) and
     ordered field Q(sqrt(2)): completeness, pairwise distinct Alice bases, exact
     Born normalization == 1, exact P_win^Q == 1 on V = 1[P > 0], 0/3^m forward
     uncovered words (plus 0/2,916 reversed Bob words on F7 7x7 & Peres-33 7x7),
     L_minmax_sum == L_minmax_max == L_harm(1,1,1) == L_poly == 0, and exact
     drop-1 Bob setting counts.
  2. Exact non-game counterexamples (10 negative controls: drop-1 truncations,
     product |00>, mixed I_9/9, exact Pythagorean rotation t=1/1000, and exact
     Collapsed-Basis Symmetry Traps for 5x9, 7x7, 4x12): exact L_minmax_sum > 0,
     L_minmax_max > 0, L_harm(1,1,1) > 0, L_poly > 0, Theorem Z2 bi-Lipschitz
     sandwich inequality, and Theorem Z2 minimax operational identity via explicit
     classical witness (f*, g*).
  3. Exact Collapsed-Basis Symmetry Trap theorem (Thm Z4) across all 5 shapes
     (5x9, 5x8, 6x7, 7x7, 4x12).
  4. Full reconciliation of all 5 numerical receipts in results/*.json against
     results/summary_r10.json (parsed strictly with Decimal, zero float() usage).
  5. 36 built-in non-vacuous hostile negative controls asserting CertError.
"""

import copy
from decimal import Decimal
from fractions import Fraction
from itertools import product
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


class CertError(Exception):
    """Raised when any exact certificate, invariant, or tamper check fails."""


def req(cond, msg):
    if not cond:
        raise CertError(msg)


# ==================== Strict JSON Parsing (Zero Floats in Exact Certs) ====================
def _reject_float(s):
    raise CertError(f"float literal forbidden in exact certificate: {s!r}")


def _reject_const(s):
    raise CertError(f"non-finite JSON constant forbidden: {s!r}")


def _no_dup_pairs(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise CertError(f"duplicate JSON key: {k!r}")
        obj[k] = v
    return obj


def load_exact_json(path):
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    return json.loads(
        raw,
        parse_float=_reject_float,
        parse_constant=_reject_const,
        object_pairs_hook=_no_dup_pairs,
    )


def load_decimal_json(path):
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    return json.loads(
        raw,
        parse_float=Decimal,
        parse_constant=_reject_const,
        object_pairs_hook=_no_dup_pairs,
    )


def parse_exact_int(x, ctx):
    if isinstance(x, bool) or not isinstance(x, int):
        raise CertError(f"{ctx}: expected strict int, got {type(x).__name__}")
    return x


def parse_frac(pair, ctx):
    req(isinstance(pair, list) and len(pair) == 2, f"{ctx}: expected [num, den]")
    num = parse_exact_int(pair[0], f"{ctx}[0]")
    den = parse_exact_int(pair[1], f"{ctx}[1]")
    req(den > 0, f"{ctx}: denominator must be > 0, got {den}")
    return Fraction(num, den)


def parse_c3(pair, ctx):
    req(isinstance(pair, list) and len(pair) == 2, f"{ctx}: expected [re, im_s3]")
    return (parse_frac(pair[0], f"{ctx}[0]"), parse_frac(pair[1], f"{ctx}[1]"))


def parse_q2(pair, ctx):
    req(isinstance(pair, list) and len(pair) == 2, f"{ctx}: expected [a, b_s2]")
    return (parse_frac(pair[0], f"{ctx}[0]"), parse_frac(pair[1], f"{ctx}[1]"))


# ==================== Exact Number Field Arithmetic ====================
def c3_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def c3_mul(u, v):
    return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def c3_conj(u):
    return (u[0], -u[1])


def c3_abs2(u):
    return u[0] * u[0] + 3 * u[1] * u[1]


def c3_scale(u, r):
    return (u[0] * r, u[1] * r)


def q2_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def q2_mul(u, v):
    return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def q2_inv(u):
    den = u[0] * u[0] - 2 * u[1] * u[1]
    req(den != 0, "division by zero in Q(sqrt(2))")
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


# ==================== Exact POVM & Zero-Iff-Game Verification ====================
def parse_povm_list(raw_sets, field, ctx):
    req(isinstance(raw_sets, list) and len(raw_sets) >= 1, f"{ctx}: non-empty setting list required")
    out = []
    for si, povm in enumerate(raw_sets):
        req(isinstance(povm, list) and len(povm) >= 2, f"{ctx}[{si}]: need >=2 outcomes")
        parsed = []
        for oi, eff in enumerate(povm):
            req(isinstance(eff, dict) and set(eff.keys()) == {"w", "v"},
                f"{ctx}[{si}][{oi}]: expected keys {{w, v}}")
            w = parse_frac(eff["w"], f"{ctx}[{si}][{oi}].w")
            req(w > 0, f"{ctx}[{si}][{oi}]: weight must be strictly positive, got {w}")
            rv = eff["v"]
            req(isinstance(rv, list) and len(rv) == 3, f"{ctx}[{si}][{oi}].v: length 3 required")
            if field == "Q(sqrt(-3))":
                v = [parse_c3(rv[i], f"{ctx}[{si}][{oi}].v[{i}]") for i in range(3)]
            elif field == "Q(sqrt(2))":
                v = [parse_q2(rv[i], f"{ctx}[{si}][{oi}].v[{i}]") for i in range(3)]
            else:
                raise CertError(f"unsupported field: {field!r}")
            parsed.append((w, v))
        out.append(parsed)
    return out


def effect_proj_c3(w, v):
    return tuple(
        tuple(c3_scale(c3_mul(v[i], c3_conj(v[j])), w) for j in range(3))
        for i in range(3)
    )


def effect_proj_q2(w, v):
    return tuple(
        tuple((q2_mul(v[i], v[j])[0] * w, q2_mul(v[i], v[j])[1] * w) for j in range(3))
        for i in range(3)
    )


def verify_distinct_settings(sets, field, ctx):
    """Verify every setting defines a distinct unordered set of POVM effects."""
    sigs = set()
    for si, povm in enumerate(sets):
        if field == "Q(sqrt(-3))":
            sig = frozenset(effect_proj_c3(w, v) for w, v in povm)
        else:
            sig = frozenset(effect_proj_q2(w, v) for w, v in povm)
        req(sig not in sigs, f"{ctx}: duplicate setting detected at index {si}")
        sigs.add(sig)


def verify_completeness_and_probs_c3(alice, bob, state_kind, ctx):
    z0 = (Fraction(0), Fraction(0))
    o1 = (Fraction(1), Fraction(0))
    for label, sets in (("alice", alice), ("bob", bob)):
        for idx, povm in enumerate(sets):
            for i in range(3):
                for j in range(3):
                    s = z0
                    for w, v in povm:
                        s = c3_add(s, c3_scale(c3_mul(v[i], c3_conj(v[j])), w))
                    tgt = o1 if i == j else z0
                    req(s == tgt, f"{ctx} {label}[{idx}] completeness failed at ({i},{j})")

    m, n = len(alice), len(bob)
    P = []
    for x in range(m):
        Px = []
        for a, (wa, ua) in enumerate(alice[x]):
            Pxa = []
            for y in range(n):
                Pxay = []
                for b, (wb, vb) in enumerate(bob[y]):
                    if state_kind == "phi3":
                        dot = z0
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
                        raise CertError(f"{ctx}: unknown state {state_kind!r}")
                    req(prob >= 0, f"{ctx}: negative probability")
                    Pxay.append(prob)
                Pxa.append(Pxay)
            Px.append(Pxa)
        P.append(Px)

    for x in range(m):
        for y in range(n):
            tot = Fraction(0)
            pwin = Fraction(0)
            for a in range(len(alice[x])):
                for b in range(len(bob[y])):
                    pv = P[x][a][y][b]
                    tot += pv
                    if pv > 0:
                        pwin += pv
            req(tot == Fraction(1), f"{ctx}: Born sum != 1 at ({x},{y}): {tot}")
            req(pwin == Fraction(1), f"{ctx}: support P_win != 1 at ({x},{y})")
    return P


def verify_completeness_and_probs_q2(alice, bob, state_kind, ctx):
    req(state_kind == "phi3", f"{ctx}: Q(sqrt(2)) control expects state phi3")
    z0 = (Fraction(0), Fraction(0))
    o1 = (Fraction(1), Fraction(0))
    for label, sets in (("alice", alice), ("bob", bob)):
        for idx, povm in enumerate(sets):
            for i in range(3):
                for j in range(3):
                    s = z0
                    for w, v in povm:
                        t = q2_mul(v[i], v[j])
                        s = q2_add(s, (t[0] * w, t[1] * w))
                    tgt = o1 if i == j else z0
                    req(s == tgt, f"{ctx} {label}[{idx}] completeness failed at ({i},{j})")

    m, n = len(alice), len(bob)
    P = []
    for x in range(m):
        Px = []
        for a, (wa, ua) in enumerate(alice[x]):
            Pxa = []
            for y in range(n):
                Pxay = []
                for b, (wb, vb) in enumerate(bob[y]):
                    dot = z0
                    for i in range(3):
                        dot = q2_add(dot, q2_mul(ua[i], vb[i]))
                    sq = q2_mul(dot, dot)
                    c = Fraction(1, 3) * wa * wb
                    prob = (sq[0] * c, sq[1] * c)
                    req(q2_cmp(prob, z0) >= 0, f"{ctx}: negative Q(sqrt(2)) prob")
                    Pxay.append(prob)
                Pxa.append(Pxay)
            Px.append(Pxa)
        P.append(Px)

    for x in range(m):
        for y in range(n):
            tot = z0
            pwin = z0
            for a in range(len(alice[x])):
                for b in range(len(bob[y])):
                    pv = P[x][a][y][b]
                    tot = q2_add(tot, pv)
                    if q2_is_pos(pv):
                        pwin = q2_add(pwin, pv)
            req(tot == o1, f"{ctx}: Born sum != 1 at ({x},{y})")
            req(pwin == o1, f"{ctx}: support P_win != 1 at ({x},{y})")
    return P


def verify_reversed_uncovered_zero(P, is_q2, ctx):
    """Independent reversed-direction check: all prod_y kB[y] Bob words excluded by Alice."""
    m = len(P)
    n = len(P[0][0])
    kA = [len(P[x]) for x in range(m)]
    kB = [len(P[0][0][y]) for y in range(n)]
    for g in product(*[range(k) for k in kB]):
        covered = False
        for x in range(m):
            all_hit = True
            for a in range(kA[x]):
                hit_a = False
                for y in range(n):
                    v = P[x][a][y][g[y]]
                    if (q2_is_zero(v) if is_q2 else (v == 0)):
                        hit_a = True
                        break
                if not hit_a:
                    all_hit = False
                    break
            if all_hit:
                covered = True
                break
        req(covered, f"{ctx}: reversed Bob word {g} survived!")


def verify_losses_frac(P, exp, expect_game, ctx):
    m = len(P)
    n = len(P[0][0])
    kA = [len(P[x]) for x in range(m)]
    kB = [len(P[0][0][y]) for y in range(n)]
    req(exp["m"] == m and exp["n"] == n and exp["kA"] == kA and exp["kB"] == kB,
        f"{ctx}: shape mismatch")

    L_mm_sum = Fraction(0)
    L_mm_max = Fraction(0)
    L_harm = Fraction(0)
    L_poly = Fraction(0)
    uncov = 0
    bob_kills = [0] * n
    drop1_uncov = [0] * n

    for f in product(*[range(k) for k in kA]):
        w_mm = None
        w_harm_inv = Fraction(0)
        w_harm_zero = False
        w_poly = Fraction(1)
        y_kills = []

        for y in range(n):
            kb = kB[y]
            my_mm = Fraction(0)
            my_harm = Fraction(0)
            my_poly = Fraction(0)
            for b in range(kb):
                vals = [P[x][f[x]][y][b] for x in range(m)]
                mn = min(vals)
                if mn > my_mm:
                    my_mm = mn
                if mn > 0:
                    inv_sum = sum((Fraction(1) / v for v in vals), Fraction(0))
                    my_harm += Fraction(m) / inv_sum
                    pr = Fraction(1)
                    for v in vals:
                        pr *= v
                    my_poly += pr
            my_harm /= Fraction(kb)
            if my_mm == 0:
                bob_kills[y] += 1
                y_kills.append(y)
            if w_mm is None or my_mm < w_mm:
                w_mm = my_mm
            if my_harm == 0:
                w_harm_zero = True
            elif not w_harm_zero:
                w_harm_inv += Fraction(1) / my_harm
            w_poly *= my_poly

        if len(y_kills) == 1:
            drop1_uncov[y_kills[0]] += 1
        if w_mm > 0:
            uncov += 1
            L_mm_sum += w_mm
            if w_mm > L_mm_max:
                L_mm_max = w_mm
        if not w_harm_zero:
            L_harm += Fraction(n) / w_harm_inv
        L_poly += w_poly

    if expect_game:
        req(uncov == 0, f"{ctx}: expected 0 uncovered words, got {uncov}")
        req(L_mm_sum == 0 and L_mm_max == 0 and L_harm == 0 and L_poly == 0,
            f"{ctx}: positive game must have all exact losses == 0")
    else:
        req(uncov > 0, f"{ctx}: negative control must have >0 uncovered words")
        req(L_mm_sum > 0 and L_mm_max > 0 and L_harm > 0 and L_poly > 0,
            f"{ctx}: negative control must have all exact losses > 0")

    kb_max = max(kB)
    req(L_mm_sum <= kb_max * L_harm, f"{ctx}: Theorem Z2 lower bi-Lipschitz violated")
    req(L_harm <= m * n * L_mm_sum, f"{ctx}: Theorem Z2 upper bi-Lipschitz violated")

    req(exp["uncovered_words"] == uncov, f"{ctx}: uncovered_words mismatch")
    req(parse_frac(exp["L_minmax_sum"], f"{ctx}.L_minmax_sum") == L_mm_sum, f"{ctx}: L_minmax_sum mismatch")
    req(parse_frac(exp["L_minmax_max"], f"{ctx}.L_minmax_max") == L_mm_max, f"{ctx}: L_minmax_max mismatch")
    req(parse_frac(exp["L_harm_111"], f"{ctx}.L_harm_111") == L_harm, f"{ctx}: L_harm_111 mismatch")
    req(exp["L_poly_is_zero"] is (L_poly == 0), f"{ctx}: L_poly_is_zero mismatch")
    req(exp["L_poly_positive"] is (L_poly > 0), f"{ctx}: L_poly_positive mismatch")
    req(exp["bob_kills"] == bob_kills, f"{ctx}: bob_kills mismatch")
    req(exp["drop1_uncov"] == drop1_uncov, f"{ctx}: drop1_uncov mismatch")

    if not expect_game:
        wf = exp["witness_f"]
        wg = exp["witness_g"]
        req(isinstance(wf, list) and len(wf) == m, f"{ctx}: invalid witness_f")
        req(isinstance(wg, list) and len(wg) == n, f"{ctx}: invalid witness_g")
        for x in range(m):
            xi = parse_exact_int(wf[x], f"{ctx}.wf[{x}]")
            req(0 <= xi < kA[x], f"{ctx}: witness_f out of range")
        for y in range(n):
            yi = parse_exact_int(wg[y], f"{ctx}.wg[{y}]")
            req(0 <= yi < kB[y], f"{ctx}: witness_g out of range")
        wmin = min(P[x][wf[x]][y][wg[y]] for x in range(m) for y in range(n))
        req(wmin == L_mm_max, f"{ctx}: minimax identity failed: witness min {wmin} != L_mm_max {L_mm_max}")
    else:
        req(exp["witness_f"] is None and exp["witness_g"] is None, f"{ctx}: game must not have witness")


def verify_losses_q2(P, exp, expect_game, ctx):
    z0 = (Fraction(0), Fraction(0))
    o1 = (Fraction(1), Fraction(0))
    m = len(P)
    n = len(P[0][0])
    kA = [len(P[x]) for x in range(m)]
    kB = [len(P[0][0][y]) for y in range(n)]
    req(exp["m"] == m and exp["n"] == n and exp["kA"] == kA and exp["kB"] == kB,
        f"{ctx}: shape mismatch")

    L_mm_sum = z0
    L_mm_max = z0
    L_harm = z0
    L_poly = z0
    uncov = 0
    bob_kills = [0] * n
    drop1_uncov = [0] * n

    for f in product(*[range(k) for k in kA]):
        w_mm = None
        w_harm_inv = z0
        w_harm_zero = False
        w_poly = o1
        y_kills = []

        for y in range(n):
            kb = kB[y]
            my_mm = z0
            my_harm = z0
            my_poly = z0
            for b in range(kb):
                vals = [P[x][f[x]][y][b] for x in range(m)]
                mn = vals[0]
                for v in vals[1:]:
                    if q2_cmp(v, mn) < 0:
                        mn = v
                if q2_cmp(mn, my_mm) > 0:
                    my_mm = mn
                if q2_is_pos(mn):
                    inv_sum = z0
                    for v in vals:
                        inv_sum = q2_add(inv_sum, q2_inv(v))
                    my_harm = q2_add(my_harm, q2_div((Fraction(m), Fraction(0)), inv_sum))
                    pr = o1
                    for v in vals:
                        pr = q2_mul(pr, v)
                    my_poly = q2_add(my_poly, pr)
            my_harm = (my_harm[0] / kb, my_harm[1] / kb)
            if q2_is_zero(my_mm):
                bob_kills[y] += 1
                y_kills.append(y)
            if w_mm is None or q2_cmp(my_mm, w_mm) < 0:
                w_mm = my_mm
            if q2_is_zero(my_harm):
                w_harm_zero = True
            elif not w_harm_zero:
                w_harm_inv = q2_add(w_harm_inv, q2_inv(my_harm))
            w_poly = q2_mul(w_poly, my_poly)

        if len(y_kills) == 1:
            drop1_uncov[y_kills[0]] += 1
        if q2_is_pos(w_mm):
            uncov += 1
            L_mm_sum = q2_add(L_mm_sum, w_mm)
            if q2_cmp(w_mm, L_mm_max) > 0:
                L_mm_max = w_mm
        if not w_harm_zero:
            L_harm = q2_add(L_harm, q2_div((Fraction(n), Fraction(0)), w_harm_inv))
        L_poly = q2_add(L_poly, w_poly)

    if expect_game:
        req(uncov == 0, f"{ctx}: expected 0 uncovered words, got {uncov}")
        req(q2_is_zero(L_mm_sum) and q2_is_zero(L_mm_max) and q2_is_zero(L_harm) and q2_is_zero(L_poly),
            f"{ctx}: positive Q(sqrt(2)) game must have all exact losses == 0")
    else:
        req(uncov > 0, f"{ctx}: negative control must have >0 uncovered words")
        req(q2_is_pos(L_mm_sum) and q2_is_pos(L_mm_max) and q2_is_pos(L_harm) and q2_is_pos(L_poly),
            f"{ctx}: negative Q(sqrt(2)) control must have all exact losses > 0")

    kb_max = max(kB)
    req(q2_cmp(L_mm_sum, (L_harm[0] * kb_max, L_harm[1] * kb_max)) <= 0, f"{ctx}: Z2 lower failed")
    req(q2_cmp(L_harm, (L_mm_sum[0] * (m * n), L_mm_sum[1] * (m * n))) <= 0, f"{ctx}: Z2 upper failed")

    req(exp["uncovered_words"] == uncov, f"{ctx}: uncovered_words mismatch")
    req(parse_q2(exp["L_minmax_sum_q2"], f"{ctx}.L_minmax_sum_q2") == L_mm_sum, f"{ctx}: L_mm_sum mismatch")
    req(parse_q2(exp["L_minmax_max_q2"], f"{ctx}.L_minmax_max_q2") == L_mm_max, f"{ctx}: L_mm_max mismatch")
    req(parse_q2(exp["L_harm_111_q2"], f"{ctx}.L_harm_111_q2") == L_harm, f"{ctx}: L_harm mismatch")
    req(exp["L_poly_is_zero"] is q2_is_zero(L_poly), f"{ctx}: L_poly_is_zero mismatch")
    req(exp["L_poly_positive"] is q2_is_pos(L_poly), f"{ctx}: L_poly_positive mismatch")
    req(exp["bob_kills"] == bob_kills, f"{ctx}: bob_kills mismatch")
    req(exp["drop1_uncov"] == drop1_uncov, f"{ctx}: drop1_uncov mismatch")

    if not expect_game:
        wf = exp["witness_f"]
        wg = exp["witness_g"]
        req(isinstance(wf, list) and len(wf) == m and isinstance(wg, list) and len(wg) == n, f"{ctx}: bad witness")
        wmin = None
        for x in range(m):
            xi = parse_exact_int(wf[x], f"{ctx}.wf[{x}]")
            req(0 <= xi < kA[x], f"{ctx}: wf range")
            for y in range(n):
                yi = parse_exact_int(wg[y], f"{ctx}.wg[{y}]")
                req(0 <= yi < kB[y], f"{ctx}: wg range")
                v = P[x][xi][y][yi]
                if wmin is None or q2_cmp(v, wmin) < 0:
                    wmin = v
        req(wmin == L_mm_max, f"{ctx}: Q(sqrt(2)) minimax identity failed")
    else:
        req(exp["witness_f"] is None and exp["witness_g"] is None, f"{ctx}: game must not have witness")


def verify_single_control(entry, expect_game, ctx, check_rev=False):
    req(isinstance(entry, dict) and set(entry.keys()) == {"field", "state", "alice", "bob", "expected"},
        f"{ctx}: unexpected entry keys")
    field = entry["field"]
    st = entry["state"]
    alice = parse_povm_list(entry["alice"], field, f"{ctx}.alice")
    bob = parse_povm_list(entry["bob"], field, f"{ctx}.bob")
    if expect_game:
        verify_distinct_settings(alice, field, f"{ctx}.alice")
        verify_distinct_settings(bob, field, f"{ctx}.bob")
    if field == "Q(sqrt(-3))":
        P = verify_completeness_and_probs_c3(alice, bob, st, ctx)
        verify_losses_frac(P, entry["expected"], expect_game, ctx)
        if check_rev:
            verify_reversed_uncovered_zero(P, False, ctx)
    elif field == "Q(sqrt(2))":
        P = verify_completeness_and_probs_q2(alice, bob, st, ctx)
        verify_losses_q2(P, entry["expected"], expect_game, ctx)
        if check_rev:
            verify_reversed_uncovered_zero(P, True, ctx)
    else:
        raise CertError(f"{ctx}: unsupported field {field!r}")


def verify_exact_controls_cert(cert):
    req(isinstance(cert, dict) and set(cert.keys()) == {"kind", "positive_controls", "negative_controls"},
        "exact_controls: unexpected top-level keys")
    req(cert["kind"] == "pattern_free_exact_controls_r10", f"bad kind: {cert['kind']!r}")
    pos = cert["positive_controls"]
    neg = cert["negative_controls"]
    req(set(pos.keys()) == {"cabello_5x9", "f7_7x7", "peres33_7x7", "titov_4x12"},
        f"unexpected positive_controls keys: {sorted(pos.keys())}")
    expected_neg = {
        "cabello_5x8_drop1", "f7_7x6_drop1_trine", "peres33_7x6_drop1_tet",
        "titov_4x11_drop1", "cabello_5x9_product_00", "cabello_5x9_mixed_I9",
        "cabello_5x9_rot_1e3", "collapsed_trap_5x9", "collapsed_trap_7x7",
        "collapsed_trap_4x12",
    }
    req(set(neg.keys()) == expected_neg, f"unexpected negative_controls keys: {sorted(neg.keys())}")

    for name in sorted(pos.keys()):
        verify_single_control(pos[name], True, f"pos.{name}", check_rev=(name in ("f7_7x7", "peres33_7x7")))
    for name in sorted(neg.keys()):
        verify_single_control(neg[name], False, f"neg.{name}", check_rev=False)

    # Verify Theorem Z4 (Collapsed-Basis Symmetry Trap) directly for all 5 shapes
    z0 = (Fraction(0), Fraction(0))
    o1 = (Fraction(1), Fraction(0))
    om = (Fraction(-1, 2), Fraction(1, 2))
    om2 = (Fraction(-1, 2), Fraction(-1, 2))
    std = [(Fraction(1), [o1, z0, z0]), (Fraction(1), [z0, o1, z0]), (Fraction(1), [z0, z0, o1])]
    f3 = [
        (Fraction(1, 3), [o1, o1, o1]),
        (Fraction(1, 3), [o1, om, om2]),
        (Fraction(1, 3), [o1, om2, om]),
    ]
    tet = [
        (Fraction(1, 4), [o1, o1, o1]),
        (Fraction(1, 4), [o1, o1, (Fraction(-1), Fraction(0))]),
        (Fraction(1, 4), [o1, (Fraction(-1), Fraction(0)), o1]),
        (Fraction(1, 4), [o1, (Fraction(-1), Fraction(0)), (Fraction(-1), Fraction(0))]),
    ]
    for m, n, use4, exp_sum, exp_max in (
        (5, 9, False, Fraction(1, 3), Fraction(1, 9)),
        (5, 8, False, Fraction(1, 3), Fraction(1, 9)),
        (6, 7, False, Fraction(1, 3), Fraction(1, 9)),
        (7, 7, True,  Fraction(1, 4), Fraction(1, 12)),
        (4, 12, True, Fraction(1, 4), Fraction(1, 12)),
    ):
        A = [std] * m
        if use4:
            std4 = [(Fraction(1), [o1, z0, z0]), (Fraction(1), [z0, o1, z0]),
                    (Fraction(1, 2), [z0, z0, o1]), (Fraction(1, 2), [z0, z0, o1])]
            B = [std4] + [tet] * (n - 1)
        else:
            B = [std] + [f3] * (n - 1)
        P = verify_completeness_and_probs_c3(A, B, "phi3", f"thmZ4_{m}x{n}")
        uncov = 0
        lsum = Fraction(0)
        lmax = Fraction(0)
        for f in product(range(3), repeat=m):
            w_mm = min(
                max(min(P[x][f[x]][y][b] for x in range(m)) for b in range(len(B[y])))
                for y in range(n)
            )
            if w_mm > 0:
                uncov += 1
                lsum += w_mm
                if w_mm > lmax:
                    lmax = w_mm
        req(uncov == 3 and lsum == exp_sum and lmax == exp_max,
            f"Thm Z4 failed on {m}x{n}: uncov={uncov} lsum={lsum} lmax={lmax}")
    return len(pos), len(neg)


# ==================== Numerical Receipt Reconciliation (Zero Floats) ====================
def verify_reconciliation_data(summary, basin, gate, extra, targ):
    req(summary.get("kind") == "pattern_free_summary_r10", "bad summary_r10 kind")
    req(basin.get("kind") == "basin_and_landscape_diagnostics_r10", "bad basin kind")
    req(gate.get("kind") == "rediscovery_gate_r10", "bad gate kind")
    req(extra.get("kind") == "extra_landscape_diagnostics_r10", "bad extra kind")
    req(targ.get("kind") == "target_5x8_6x7_scan_r10", "bad target kind")

    req(set(basin["benchmarks"].keys()) == {
        "cabello_5x9", "f7_7x7", "peres33_7x7_real", "peres33_7x7_cpx", "titov_4x12"
    }, "missing basin benchmark")
    for bname, bobj in basin["benchmarks"].items():
        bs = summary["basin_summary"][bname]
        jb = bobj["joint_basin"]
        req(sum(parse_exact_int(r["trials"], "jb.t") for r in jb) == bs["joint_trials_total"],
            f"basin joint_trials mismatch on {bname}")
        req(sum(parse_exact_int(r["success"], "jb.s") for r in jb) == bs["joint_success_total"],
            f"basin joint_success mismatch on {bname}")
        req(bobj["bob_random_alice_exact"]["success"] == bs["bob_rand_succ"],
            f"basin bob_rand mismatch on {bname}")
        req(bobj["alice_random_bob_exact"]["success"] == bs["alice_rand_succ"],
            f"basin alice_rand mismatch on {bname}")

    g_runs = gate["runs"]
    tot_g_starts = sum(parse_exact_int(r["n_starts"], "gate.n_starts") for r in g_runs)
    tot_g_hits9 = sum(parse_exact_int(r["hits_1e9"], "gate.hits_1e9") for r in g_runs)
    tot_g_hits6 = sum(parse_exact_int(r["hits_1e6"], "gate.hits_1e6") for r in g_runs)
    tot_g_hits3 = sum(parse_exact_int(r["hits_1e3"], "gate.hits_1e3") for r in g_runs)
    req(summary["gate_total_configs"] == len(g_runs), "gate_total_configs mismatch")
    req(summary["gate_total_starts"] == tot_g_starts, "gate_total_starts mismatch")
    req(summary["gate_total_hits_1e9"] == tot_g_hits9, "gate_total_hits_1e9 mismatch")
    req(summary["gate_total_hits_1e6"] == tot_g_hits6, "gate_total_hits_1e6 mismatch")
    req(summary["gate_total_hits_1e3"] == tot_g_hits3, "gate_total_hits_1e3 mismatch")

    passed_benches = 0
    for key, shape in (("bench_4x12", (4, 12)), ("bench_5x9", (5, 9)), ("bench_7x7", (7, 7))):
        sub = [r for r in g_runs if (r["m"], r["n"]) == shape]
        s_starts = sum(r["n_starts"] for r in sub)
        s_hits9 = sum(r["hits_1e9"] for r in sub)
        if s_hits9 > 0:
            passed_benches += 1
        b_rec = summary[key]
        req(b_rec["configs"] == len(sub) and b_rec["starts"] == s_starts and b_rec["hits_1e9"] == s_hits9,
            f"summary count mismatch for {key}")
        req(Decimal(b_rec["best_mm_sum"]) == min(r["best_mm_sum"] for r in sub),
            f"best_mm_sum mismatch for {key}")
        req(Decimal(b_rec["best_mm_max"]) == min(r["best_mm_max"] for r in sub),
            f"best_mm_max mismatch for {key}")
        req(b_rec["min_uncov_1e9"] == min(r["min_uncov_1e9"] for r in sub),
            f"min_uncov_1e9 mismatch for {key}")
    req(summary["benchmarks_passed"] == passed_benches, "benchmarks_passed mismatch")
    req(summary["rediscovery_gate_passed"] is (passed_benches == 3), "rediscovery_gate_passed mismatch")

    # Extra diagnostics reconciliation
    all_strict = all(
        parse_exact_int(row["n_desc_1e4"], "ed") == 0 and parse_exact_int(row["n_neg_curv"], "ec") == 0
        for row in extra["local_min_curvature"]
    )
    req(len(extra["local_min_curvature"]) == 3, "expected 3 local_min_curvature entries")
    req(summary["extra_local_min_all_strict"] is all_strict, "extra_local_min_all_strict mismatch")
    sp_map = {
        f"{row['bench']}_{row['mode']}": f"{row['success']}/{row['trials']}"
        for row in extra["single_party_anti_collapse"]
    }
    req(summary["extra_single_party_anti_collapse"] == sp_map, "single_party_anti_collapse mismatch")
    lp_map = {row["name"]: str(row["avg_log10_L_poly"]) for row in extra["l_poly_underflow"]}
    req(summary["extra_l_poly_avg_log10"] == lp_map, "l_poly_underflow mismatch")

    t_runs = targ["runs"]
    tot_t_starts = sum(parse_exact_int(r["n_starts"], "target.n_starts") for r in t_runs)
    tot_t_hits9 = sum(parse_exact_int(r["hits_1e9"], "target.hits_1e9") for r in t_runs)
    req(summary["target_total_configs"] == len(t_runs), "target_total_configs mismatch")
    req(summary["target_total_starts"] == tot_t_starts, "target_total_starts mismatch")
    req(summary["target_total_hits_1e9"] == tot_t_hits9, "target_total_hits_1e9 mismatch")
    for key, shape in (("target_5x8", (5, 8)), ("target_6x7", (6, 7))):
        sub = [r for r in t_runs if (r["m"], r["n"]) == shape]
        t_rec = summary[key]
        req(t_rec["configs"] == len(sub)
            and t_rec["starts"] == sum(r["n_starts"] for r in sub)
            and t_rec["hits_1e9"] == sum(r["hits_1e9"] for r in sub),
            f"summary count mismatch for {key}")
        req(Decimal(t_rec["best_mm_sum"]) == min(r["best_mm_sum"] for r in sub),
            f"best_mm_sum mismatch for {key}")
        req(Decimal(t_rec["best_mm_max"]) == min(r["best_mm_max"] for r in sub),
            f"best_mm_max mismatch for {key}")

    return {
        "gate_configs": len(g_runs),
        "gate_starts": tot_g_starts,
        "gate_hits9": tot_g_hits9,
        "target_configs": len(t_runs),
        "target_starts": tot_t_starts,
        "target_hits9": tot_t_hits9,
    }


def load_all_results():
    res_dir = os.path.join(HERE, "results")
    summary = load_decimal_json(os.path.join(res_dir, "summary_r10.json"))
    basin = load_decimal_json(os.path.join(res_dir, "basin_diagnostics_r10.json"))
    gate = load_decimal_json(os.path.join(res_dir, "rediscovery_gate_r10.json"))
    extra = load_decimal_json(os.path.join(res_dir, "extra_diagnostics_r10.json"))
    targ = load_decimal_json(os.path.join(res_dir, "target_5x8_6x7_r10.json"))
    return summary, basin, gate, extra, targ


# ==================== Built-in Hostile Negative Controls (36/36) ====================
def run_negative_controls(base_cert, res_tuple):
    passed = 0

    def expect_reject(name, fn):
        nonlocal passed
        try:
            fn()
        except CertError:
            passed += 1
            return
        raise AssertionError(f"Negative control FAILED to reject: {name}")

    def mut(fn):
        c = copy.deepcopy(base_cert)
        fn(c)
        return c

    def mut_single(bucket, key, fn):
        e = copy.deepcopy(base_cert[bucket][key])
        fn(e)
        return e

    # NC1-NC3: JSON parser hardening (duplicate keys, float literal, NaN)
    expect_reject("nc01_dup_key", lambda: json.loads('{"a":1,"a":2}', object_pairs_hook=_no_dup_pairs))
    expect_reject("nc02_float_lit", lambda: json.loads('{"a":1.5}', parse_float=_reject_float))
    expect_reject("nc03_nan_const", lambda: json.loads('{"a":NaN}', parse_constant=_reject_const))

    # NC4-NC7: Top-level structure & kind tampering
    expect_reject("nc04_bad_kind", lambda: verify_exact_controls_cert(mut(lambda c: c.__setitem__("kind", "wrong"))))
    expect_reject("nc05_extra_top_key", lambda: verify_exact_controls_cert(mut(lambda c: c.__setitem__("extra", 1))))
    expect_reject("nc06_missing_pos", lambda: verify_exact_controls_cert(mut(lambda c: c["positive_controls"].pop("cabello_5x9"))))
    expect_reject("nc07_missing_neg", lambda: verify_exact_controls_cert(mut(lambda c: c["negative_controls"].pop("collapsed_trap_5x9"))))

    # NC8-NC11: Type & rational parsing tampers
    expect_reject("nc08_bool_weight", lambda: parse_exact_int(True, "nc08"))
    expect_reject("nc09_zero_den", lambda: parse_frac([1, 0], "nc09"))
    expect_reject("nc10_neg_den", lambda: parse_frac([1, -2], "nc10"))
    expect_reject("nc11_bad_field", lambda: verify_single_control(
        mut_single("positive_controls", "cabello_5x9", lambda e: e.__setitem__("field", "Q(i)")),
        True, "nc11"))

    # NC12-NC16: POVM completeness, weight sign, and distinctness tampers
    expect_reject("nc12_zero_weight", lambda: verify_single_control(
        mut_single("positive_controls", "cabello_5x9", lambda e: e["bob"][0][0].__setitem__("w", [0, 1])), True, "nc12"))
    expect_reject("nc13_neg_weight", lambda: verify_single_control(
        mut_single("positive_controls", "titov_4x12", lambda e: e["bob"][0][0].__setitem__("w", [-1, 3])), True, "nc13"))
    expect_reject("nc14_bob_comp_c3", lambda: verify_single_control(
        mut_single("positive_controls", "cabello_5x9", lambda e: e["bob"][0][0].__setitem__("w", [2, 1])), True, "nc14"))
    expect_reject("nc15_alice_comp_c3", lambda: verify_single_control(
        mut_single("positive_controls", "f7_7x7", lambda e: e["alice"][1][0]["v"].__setitem__(0, [[2, 1], [0, 1]])), True, "nc15"))
    expect_reject("nc16_bob_comp_q2", lambda: verify_single_control(
        mut_single("positive_controls", "peres33_7x7", lambda e: e["bob"][6][0].__setitem__("w", [1, 2])), True, "nc16"))

    # NC17-NC20: Drop-1 game falsely passed as positive game (0 uncovered required!)
    expect_reject("nc17_cabello_5x8_as_game", lambda: verify_single_control(
        base_cert["negative_controls"]["cabello_5x8_drop1"], True, "nc17"))
    expect_reject("nc18_f7_7x6_as_game", lambda: verify_single_control(
        base_cert["negative_controls"]["f7_7x6_drop1_trine"], True, "nc18"))
    expect_reject("nc19_peres_7x6_as_game", lambda: verify_single_control(
        base_cert["negative_controls"]["peres33_7x6_drop1_tet"], True, "nc19"))
    expect_reject("nc20_titov_4x11_as_game", lambda: verify_single_control(
        base_cert["negative_controls"]["titov_4x11_drop1"], True, "nc20"))

    # NC21-NC24: Classical / product / rotated / collapsed-trap passed as positive game
    expect_reject("nc21_product_as_game", lambda: verify_single_control(
        base_cert["negative_controls"]["cabello_5x9_product_00"], True, "nc21"))
    expect_reject("nc22_mixed_as_game", lambda: verify_single_control(
        base_cert["negative_controls"]["cabello_5x9_mixed_I9"], True, "nc22"))
    expect_reject("nc23_rot1e3_as_game", lambda: verify_single_control(
        base_cert["negative_controls"]["cabello_5x9_rot_1e3"], True, "nc23"))
    expect_reject("nc24_trap59_as_game", lambda: verify_single_control(
        base_cert["negative_controls"]["collapsed_trap_5x9"], True, "nc24"))

    # NC25-NC26: Genuine games falsely passed as negative controls
    expect_reject("nc25_cabello_as_neg", lambda: verify_single_control(
        base_cert["positive_controls"]["cabello_5x9"], False, "nc25"))
    expect_reject("nc26_peres_as_neg", lambda: verify_single_control(
        base_cert["positive_controls"]["peres33_7x7"], False, "nc26"))

    # NC27-NC32: Tampering expected exact losses, drop1, witness, or L_poly flags
    expect_reject("nc27_tamper_lsum", lambda: verify_single_control(
        mut_single("negative_controls", "collapsed_trap_5x9", lambda e: e["expected"].__setitem__("L_minmax_sum", [1, 4])), False, "nc27"))
    expect_reject("nc28_tamper_lharm", lambda: verify_single_control(
        mut_single("negative_controls", "cabello_5x8_drop1", lambda e: e["expected"].__setitem__("L_harm_111", [1, 2])), False, "nc28"))
    expect_reject("nc29_tamper_witness_c3", lambda: verify_single_control(
        mut_single("negative_controls", "collapsed_trap_5x9", lambda e: e["expected"].__setitem__("witness_f", [0, 1, 0, 0, 0])), False, "nc29"))
    expect_reject("nc30_tamper_witness_q2", lambda: verify_single_control(
        mut_single("negative_controls", "peres33_7x6_drop1_tet", lambda e: e["expected"].__setitem__("witness_f", [0, 0, 0, 0, 0, 0, 0])), False, "nc30"))
    expect_reject("nc31_tamper_drop1", lambda: verify_single_control(
        mut_single("positive_controls", "cabello_5x9", lambda e: e["expected"]["drop1_uncov"].__setitem__(0, 7)), True, "nc31"))
    expect_reject("nc32_tamper_poly_flag", lambda: verify_single_control(
        mut_single("negative_controls", "titov_4x11_drop1", lambda e: e["expected"].__setitem__("L_poly_positive", False)), False, "nc32"))

    # NC33-NC36: Tampering numerical receipt reconciliation
    summary, basin, gate, extra, targ = res_tuple
    def mut_sum(fn):
        s = copy.deepcopy(summary)
        fn(s)
        return s

    expect_reject("nc33_forged_gate_pass", lambda: verify_reconciliation_data(
        mut_sum(lambda s: s.__setitem__("rediscovery_gate_passed", True)), basin, gate, extra, targ))
    expect_reject("nc34_forged_gate_hits", lambda: verify_reconciliation_data(
        mut_sum(lambda s: s.__setitem__("gate_total_hits_1e9", 1)), basin, gate, extra, targ))
    expect_reject("nc35_forged_target_starts", lambda: verify_reconciliation_data(
        mut_sum(lambda s: s["target_5x8"].__setitem__("starts", 9999)), basin, gate, extra, targ))
    expect_reject("nc36_forged_strict_lmin", lambda: verify_reconciliation_data(
        mut_sum(lambda s: s.__setitem__("extra_local_min_all_strict", False)), basin, gate, extra, targ))

    assert passed == 36, f"Expected 36 negative controls, passed {passed}"
    return passed


def main():
    if not __debug__ or sys.flags.optimize != 0 or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
        sys.stderr.write("ERROR: must run with assertions enabled (no -O / PYTHONOPTIMIZE)\n")
        sys.exit(1)
    if len(sys.argv) > 1:
        sys.stderr.write(f"ERROR: unexpected CLI arguments: {sys.argv[1:]}\n")
        sys.exit(2)

    t0 = time.time()
    print("=== PC-1816 Round 10 (`pattern_free`) Exact Zero-Float Verifier ===")

    cert_path = os.path.join(HERE, "certs", "exact_controls_r10.json")
    cert = load_exact_json(cert_path)
    n_pos, n_neg = verify_exact_controls_cert(cert)
    print(f"[1/3] PASS — Exact Zero-Iff-Game Controls & Thms Z1-Z4 ({n_pos} pos + {n_neg} neg + 5 Thm Z4 traps + rev 7x7)")

    res_tuple = load_all_results()
    rec = verify_reconciliation_data(*res_tuple)
    print(
        f"[2/3] PASS — Full 5-JSON Receipt Reconciliation "
        f"(gate: {rec['gate_configs']} cfgs / {rec['gate_starts']} starts / {rec['gate_hits9']} hits; "
        f"targets: {rec['target_configs']} cfgs / {rec['target_starts']} starts / {rec['target_hits9']} hits)"
    )

    nc = run_negative_controls(cert, res_tuple)
    print(f"[3/3] PASS — Built-in Hostile Negative Controls ({nc}/{nc} rejected)")

    dt = time.time() - t0
    print(f"=== ALL CHECKS PASSED ({dt:.2f}s) ===")


if __name__ == "__main__":
    main()
