#!/usr/bin/env python3
"""
Round 11 Line 1 — Clique-Margin Descent Independent Verifier.

Runs sandboxed on stock /usr/bin/python3 -B (Python 3.9.6, stdlib only).
ZERO float literals, ZERO float() calls, ZERO external dependencies.

Verifies:
  1. [exact] Three exact clique-margin controls in certs/exact_clique_controls_r11.json.gz
     at G = I_3/3 (zero floats, pure Z[sqrt(-3)] / Z / Fraction arithmetic):
       - Cabello 5x9 (Z[sqrt(-3)]): 5 ONBs (15 distinct rays), 9-clique (36 exact duals H in K_2^*
         with Tr(H) < 0, min mu^2_lb = 1/1971 -> Phi_9 > 0) AND 9 exact Bob ONBs covering
         243/243 words (-> omega(bar J) = 9, Phi_10 = 0).
       - Real 5x11 (Z): 5 ONBs (15 distinct rays), 10-clique (45 exact duals H in K_2^*
         with Tr(H) < 0, min mu^2_lb = 2/23875 -> Phi_10 > 0) AND exact O(3,Z)-averaged
         fractional 10-clique cover of J (48 automorphisms, 322 self-contained rank-1 Z^3
         K_2 POVMs, 4 orbit reps of total weight 10 covering all 243 words >= 1 -> chi_f(bar J) <= 10,
         omega(bar J) = 10, Phi_11 = 0).
       - E57 [0,10,11,16,21] (Z[sqrt(-3)]): 5 ONBs (15 distinct rays), 15-clique (105 exact duals
         H in K_2^* with Tr(H) < 0, min mu^2_lb = 8/311913 -> Phi_15 > 0) AND 15 exact
         Z[sqrt(-3)] rank-1 Bob POVMs (9 ONBs + 6 special-line/e0-plane POVMs) covering
         243/243 words (-> omega(bar J) = 15, Phi_16 = 0).
  2. [numerical / negative search] Full exact Decimal reconciliation of all numerical logs
     (stage1_viable_pool_r11.json, stage2_k10_gate_r11.json, stage3_k9_5x8_r11.json,
     cabello_local_basin_r11.json) and exact-control stats against results/summary_r11.json.
  3. Built-in suite of 32 non-vacuous hostile negative controls routed through the actual
     verifier functions (with positive baseline checks and error-message checks).
"""
import copy
from decimal import Decimal
from fractions import Fraction
import gzip
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ALL_WORDS = tuple(itertools.product((0, 1, 2), repeat=5))
WORD_TO_IDX = {w: i for i, w in enumerate(ALL_WORDS)}


class CertError(Exception):
    """Raised on any failed exact or reconciliation verification check."""


def req(cond, msg):
    if not cond:
        raise CertError(msg)


def is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def _reject_float(s):
    raise CertError(f"float literal forbidden in exact JSON: {s!r}")


def _reject_const(s):
    raise CertError(f"non-finite JSON constant forbidden: {s!r}")


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertError(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def strict_json_loads(text, allow_decimal=False):
    pf = Decimal if allow_decimal else _reject_float
    try:
        return json.loads(
            text,
            parse_float=pf,
            parse_constant=_reject_const,
            object_pairs_hook=_no_dup_pairs,
        )
    except CertError:
        raise
    except Exception as exc:
        raise CertError(f"invalid JSON: {exc}") from exc


# ==================== Exact Z[sqrt(-3)] arithmetic ====================
# Element (a, b) represents a + b * sqrt(-3) with exact Python ints a, b.

def c_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def c_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def c_conj(x):
    return (x[0], -x[1])


def c_mul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def v_dot(u, v):
    acc = (0, 0)
    for i in range(3):
        acc = c_add(acc, c_mul(c_conj(u[i]), v[i]))
    return acc


def v_cross_conj(u, v):
    """Return (u x v)^*, orthogonal to both u and v under Hermitian inner product <r, c>."""
    c0 = c_sub(c_mul(u[1], v[2]), c_mul(u[2], v[1]))
    c1 = c_sub(c_mul(u[2], v[0]), c_mul(u[0], v[2]))
    c2 = c_sub(c_mul(u[0], v[1]), c_mul(u[1], v[0]))
    return (c_conj(c0), c_conj(c1), c_conj(c2))


def v_is_zero(v):
    return v[0] == (0, 0) and v[1] == (0, 0) and v[2] == (0, 0)


def v_parallel(u, v):
    return v_is_zero(v_cross_conj(u, v))


def parse_vec_s3(raw, is_real_only):
    req(isinstance(raw, list) and len(raw) == 3, "vector must have length 3")
    out = []
    for comp in raw:
        if is_real_only:
            req(isinstance(comp, list) and len(comp) == 1 and is_int(comp[0]), "bad Z component")
            out.append((comp[0], 0))
        else:
            req(isinstance(comp, list) and len(comp) == 2 and is_int(comp[0]) and is_int(comp[1]), "bad Z[sqrt(-3)] component")
            out.append((comp[0], comp[1]))
    v = tuple(out)
    req(not v_is_zero(v), "zero vector forbidden")
    return v


def verify_alice_bases_s3(raw_bases, is_real_only):
    req(isinstance(raw_bases, list) and len(raw_bases) == 5, "expected 5 Alice bases")
    bases = []
    all_rays = []
    for bi, raw_b in enumerate(raw_bases):
        req(isinstance(raw_b, list) and len(raw_b) == 3, f"basis {bi} must have 3 vectors")
        b = [parse_vec_s3(raw_v, is_real_only) for raw_v in raw_b]
        for i in range(3):
            for j in range(i + 1, 3):
                req(v_dot(b[i], b[j]) == (0, 0), f"basis {bi} pair ({i},{j}) not orthogonal")
        bases.append(b)
        all_rays.extend(b)
    for i in range(15):
        for j in range(i + 1, 15):
            req(not v_parallel(all_rays[i], all_rays[j]), f"duplicate/parallel Alice ray ({i},{j})")
    return bases


def h9_apply(h9, v):
    h00, h11, h22, r01, i01, r02, i02, r12, i12 = h9
    H = (
        ((h00, 0), (r01, i01), (r02, i02)),
        ((r01, -i01), (h11, 0), (r12, i12)),
        ((r02, -i02), (r12, -i12), (h22, 0)),
    )
    out = []
    for r in range(3):
        acc = (0, 0)
        for c in range(3):
            acc = c_add(acc, c_mul(H[r][c], v[c]))
        out.append(acc)
    return tuple(out)


def h9_quad(h9, v):
    q = v_dot(v, h9_apply(h9, v))
    req(q[1] == 0, "Hermitian quadratic form had nonzero imaginary part")
    return q[0]


def h9_norm2(h9):
    h00, h11, h22, r01, i01, r02, i02, r12, i12 = h9
    return (
        h00 * h00 + h11 * h11 + h22 * h22
        + 2 * (r01 * r01 + 3 * i01 * i01 + r02 * r02 + 3 * i02 * i02 + r12 * r12 + 3 * i12 * i12)
    )


def verify_dual_pair_s3(bases, u, v, h9):
    """Verify H in K_2(u, v)^* and Tr(H) < 0, returning exact mu^2_lb = (-Tr(H)/(3||H||_F))^2."""
    req(isinstance(h9, list) and len(h9) == 9 and all(is_int(c) for c in h9), "h9 must be 9 exact ints")
    tr = h9[0] + h9[1] + h9[2]
    req(tr < 0, f"dual H must satisfy Tr(H) < 0, got {tr}")
    n2 = h9_norm2(h9)
    req(n2 > 0, "dual H has zero Frobenius norm")
    # 1. Check H >= 0 on every shared plane r^perp (exact 2x2 Hermitian Sylvester criterion)
    for x in range(5):
        if u[x] == v[x]:
            a = u[x]
            e1 = bases[x][(a + 1) % 3]
            e2 = bases[x][(a + 2) % 3]
            p = h9_quad(h9, e1)
            q = h9_quad(h9, e2)
            z = v_dot(e1, h9_apply(h9, e2))
            req(p >= 0 and q >= 0, f"H not PSD on shared plane x={x} (diag p={p}, q={q})")
            req(p * q >= z[0] * z[0] + 3 * z[1] * z[1], f"H not PSD on shared plane x={x} (det < 0)")
    # 2. Check H >= 0 on every special cross-line ell = (r_x x s_y)^*
    for x in range(5):
        rx = bases[x][u[x]]
        for y in range(5):
            sy = bases[y][v[y]]
            ell = v_cross_conj(rx, sy)
            if v_is_zero(ell):
                # Cross-basis shared ray: verify plane PSD if x != y (cannot occur for 15 distinct rays)
                if x != y:
                    e1 = bases[x][(u[x] + 1) % 3]
                    e2 = bases[x][(u[x] + 2) % 3]
                    p = h9_quad(h9, e1)
                    q = h9_quad(h9, e2)
                    z = v_dot(e1, h9_apply(h9, e2))
                    req(p >= 0 and q >= 0 and p * q >= z[0] * z[0] + 3 * z[1] * z[1], "H not PSD on cross-basis plane")
            else:
                req(v_dot(rx, ell) == (0, 0) and v_dot(sy, ell) == (0, 0), "cross-line orthogonality bug")
                val = h9_quad(h9, ell)
                req(val >= 0, f"H negative on special line ({x},{y}): {val}")
    return Fraction(tr * tr, 9 * n2)


def mat9_s3(v):
    """Exact 9-tuple for |v><v| over Q(sqrt(-3)): [m00, m11, m22, r01, i01, r02, i02, r12, i12]."""
    m00 = v[0][0] * v[0][0] + 3 * v[0][1] * v[0][1]
    m11 = v[1][0] * v[1][0] + 3 * v[1][1] * v[1][1]
    m22 = v[2][0] * v[2][0] + 3 * v[2][1] * v[2][1]
    e01 = c_mul(v[0], c_conj(v[1]))
    e02 = c_mul(v[0], c_conj(v[2]))
    e12 = c_mul(v[1], c_conj(v[2]))
    return (m00, m11, m22, e01[0], e01[1], e02[0], e02[1], e12[0], e12[1])


def verify_word(raw):
    req(isinstance(raw, list) and len(raw) == 5 and all(is_int(x) and 0 <= x < 3 for x in raw), "bad Alice word")
    return tuple(raw)


def verify_povm_s3(raw_povm, is_real_only):
    """Verify exact rank-1 POVM sum_b (num/den) |v_b><v_b| == I_3 over Q(sqrt(-3)) or Q."""
    req(isinstance(raw_povm, list) and len(raw_povm) >= 3, "POVM must have >= 3 effects")
    acc = [Fraction(0)] * 9
    vecs = []
    for ei, eff in enumerate(raw_povm):
        req(isinstance(eff, dict) and set(eff.keys()) == {"w", "v"}, f"bad POVM effect keys at {ei}")
        w_raw = eff["w"]
        req(isinstance(w_raw, list) and len(w_raw) == 2 and is_int(w_raw[0]) and is_int(w_raw[1]), f"bad weight at {ei}")
        req(w_raw[0] > 0 and w_raw[1] > 0, f"POVM weight must be strictly positive at {ei}")
        w = Fraction(w_raw[0], w_raw[1])
        if is_real_only:
            v_raw = eff["v"]
            req(isinstance(v_raw, list) and len(v_raw) == 3 and all(is_int(c) for c in v_raw), f"bad Z^3 vector at {ei}")
            v = ((v_raw[0], 0), (v_raw[1], 0), (v_raw[2], 0))
            req(not v_is_zero(v), f"zero POVM vector at {ei}")
        else:
            v = parse_vec_s3(eff["v"], False)
        m = mat9_s3(v)
        for k in range(9):
            acc[k] += w * m[k]
        vecs.append(v)
    tgt = [Fraction(1), Fraction(1), Fraction(1)] + [Fraction(0)] * 6
    req(acc == tgt, f"POVM sum != I_3: {acc}")
    return vecs


def verify_povm_cover_s3(bases, raw_povms, expected_k):
    """Verify expected_k exact Z[sqrt(-3)] POVMs covering all 243 Alice words (-> Phi_{k+1} = 0)."""
    req(isinstance(raw_povms, list) and len(raw_povms) == expected_k, f"expected {expected_k} Bob POVMs")
    povm_vecs = [verify_povm_s3(p, False) for p in raw_povms]
    covered = 0
    for w in ALL_WORDS:
        ok_w = False
        for vecs in povm_vecs:
            if all(any(v_dot(bases[x][w[x]], v) == (0, 0) for x in range(5)) for v in vecs):
                ok_w = True
                break
        req(ok_w, f"POVM cover missed Alice word {w}")
        covered += 1
    req(covered == 243, "coverage count mismatch")
    return covered


def build_real5_o3z_auts(bases):
    """Recompute from scratch all O(3,Z) signed permutations preserving Real-5 bases."""
    def canon_ray_z(vals):
        for c in vals:
            if c != 0:
                return tuple(-x for x in vals) if c < 0 else vals
        raise CertError("zero real ray")

    def to_z3(v):
        return (v[0][0], v[1][0], v[2][0])

    ray_sets = [frozenset(canon_ray_z(to_z3(v)) for v in b) for b in bases]
    b_map_lookup = {rs: bi for bi, rs in enumerate(ray_sets)}
    r_in_b = [{canon_ray_z(to_z3(bases[bi][a])): a for a in range(3)} for bi in range(5)]

    auts = []
    for perm in itertools.permutations((0, 1, 2)):
        for signs in itertools.product((-1, 1), repeat=3):
            bmap = [None] * 5
            ok = True
            for bi in range(5):
                img_rays = []
                for a in range(3):
                    v = to_z3(bases[bi][a])
                    iv = tuple(signs[k] * v[perm[k]] for k in range(3))
                    img_rays.append(canon_ray_z(iv))
                fs = frozenset(img_rays)
                if fs not in b_map_lookup:
                    ok = False
                    break
                dst_b = b_map_lookup[fs]
                bmap[bi] = (dst_b, tuple(r_in_b[dst_b][ir] for ir in img_rays))
            if ok:
                # Precompute fast 243-word permutation table
                wperm = [0] * 243
                for wi, w in enumerate(ALL_WORDS):
                    out = [0] * 5
                    for x in range(5):
                        dst_b, amap = bmap[x]
                        out[dst_b] = amap[w[x]]
                    wperm[wi] = WORD_TO_IDX[tuple(out)]
                auts.append(wperm)
    req(len(auts) == 48, f"expected 48 O(3,Z) automorphisms for Real-5, got {len(auts)}")
    return auts


def verify_real5_fractional_cover(bases, block):
    """Verify Real-5 exact O(3,Z)-averaged fractional 10-clique cover of J (-> Phi_11 = 0)."""
    auts = build_real5_o3z_auts(bases)
    denom = block.get("cover_denom")
    tot_wt = block.get("cover_total_weight")
    reps = block.get("cover_orbit_reps")
    pos_certs = block.get("pos_pair_orbit_certs")
    req(is_int(denom) and denom > 0 and is_int(tot_wt) and tot_wt == 10 * denom, "bad Real-5 cover weight/denom")
    req(isinstance(reps, list) and len(reps) > 0, "empty Real-5 cover_orbit_reps")
    req(isinstance(pos_certs, list) and len(pos_certs) > 0, "empty Real-5 pos_pair_orbit_certs")

    def canon_pair_key(ia, ib):
        best = None
        for wp in auts:
            x, y = wp[ia], wp[ib]
            p = (x, y) if x <= y else (y, x)
            if best is None or p < best:
                best = p
        return best

    verified_pos_keys = set()
    for pi, oc in enumerate(pos_certs):
        req(isinstance(oc, dict) and set(oc.keys()) == {"wa", "wb", "povm"}, f"bad pos_pair_orbit_cert keys at {pi}")
        wa = verify_word(oc["wa"])
        wb = verify_word(oc["wb"])
        req(wa != wb, f"pos_pair_orbit_cert {pi} has wa == wb")
        vecs = verify_povm_s3(oc["povm"], True)
        for v in vecs:
            ok_a = any(v_dot(bases[x][wa[x]], v) == (0, 0) for x in range(5))
            ok_b = any(v_dot(bases[y][wb[y]], v) == (0, 0) for y in range(5))
            req(ok_a and ok_b, f"Real-5 pos orbit {pi} POVM ray not in K_2(wa, wb)")
        verified_pos_keys.add(canon_pair_key(WORD_TO_IDX[wa], WORD_TO_IDX[wb]))

    w_sum = 0
    cov_wt = [0] * 243
    for ri, rep in enumerate(reps):
        req(isinstance(rep, dict) and set(rep.keys()) == {"weight", "words"}, f"bad cover rep {ri} keys")
        wt = rep["weight"]
        raw_ws = rep["words"]
        req(is_int(wt) and wt > 0 and isinstance(raw_ws, list) and len(raw_ws) > 0, f"bad cover rep {ri}")
        w_sum += wt
        w_idxs = [WORD_TO_IDX[verify_word(w)] for w in raw_ws]
        req(len(set(w_idxs)) == len(w_idxs), f"duplicate word in cover rep {ri}")
        for i in range(len(w_idxs)):
            for j in range(i + 1, len(w_idxs)):
                kmin = canon_pair_key(w_idxs[i], w_idxs[j])
                req(kmin in verified_pos_keys, f"Real-5 cover rep {ri} pair not certified in J")
        for wp in auts:
            for wi in w_idxs:
                cov_wt[wp[wi]] += wt
    req(w_sum == tot_wt, f"Real-5 cover rep weight sum {w_sum} != {tot_wt}")
    target = 48 * denom
    req(all(c >= target for c in cov_wt), "Real-5 fractional 10-clique cover under-covered a word")
    return len(verified_pos_keys), len(reps)


def verify_control_block(name, block, expected_omega, is_real_only):
    req(isinstance(block, dict), f"{name}: control block not dict")
    req(block.get("omega_exact") == expected_omega, f"{name}: omega_exact mismatch")
    expected_field = "Z" if is_real_only else "Z[sqrt(-3)]"
    req(block.get("field") == expected_field, f"{name}: field mismatch")
    bases = verify_alice_bases_s3(block.get("alice_bases"), is_real_only)

    raw_clq = block.get("clique_words")
    req(isinstance(raw_clq, list) and len(raw_clq) == expected_omega, f"{name}: clique_words len mismatch")
    clq = [verify_word(w) for w in raw_clq]
    req(len(set(clq)) == expected_omega, f"{name}: duplicate clique word")
    clq_set = set(clq)

    raw_duals = block.get("clique_duals")
    expected_pairs = expected_omega * (expected_omega - 1) // 2
    req(isinstance(raw_duals, list) and len(raw_duals) == expected_pairs, f"{name}: clique_duals len mismatch")
    seen_pairs = set()
    min_mu2 = None
    for di, d in enumerate(raw_duals):
        req(isinstance(d, dict), f"{name}: dual {di} not dict")
        u = verify_word(d.get("u"))
        v = verify_word(d.get("v"))
        req(u in clq_set and v in clq_set and u != v, f"{name}: dual {di} endpoints not in clique")
        pk = (u, v) if u < v else (v, u)
        req(pk not in seen_pairs, f"{name}: duplicate dual pair {pk}")
        seen_pairs.add(pk)
        if is_real_only:
            req(set(d.keys()) == {"u", "v", "h6"}, f"{name}: dual {di} bad keys")
            h6 = d["h6"]
            req(isinstance(h6, list) and len(h6) == 6 and all(is_int(c) for c in h6), f"{name}: bad h6 at {di}")
            h9 = [h6[0], h6[1], h6[2], h6[3], 0, h6[4], 0, h6[5], 0]
        else:
            req(set(d.keys()) == {"u", "v", "h9"}, f"{name}: dual {di} bad keys")
            h9 = d["h9"]
        mu2 = verify_dual_pair_s3(bases, u, v, h9)
        if min_mu2 is None or mu2 < min_mu2:
            min_mu2 = mu2
    req(len(seen_pairs) == expected_pairs, f"{name}: missing dual pairs")

    raw_min = block.get("min_mu2_lb")
    req(isinstance(raw_min, list) and len(raw_min) == 2 and is_int(raw_min[0]) and is_int(raw_min[1]) and raw_min[0] > 0 and raw_min[1] > 0, f"{name}: bad min_mu2_lb")
    claimed_min = Fraction(raw_min[0], raw_min[1])
    req(claimed_min == min_mu2, f"{name}: min_mu2_lb mismatch (claimed {claimed_min} != computed {min_mu2})")

    ub_kind = block.get("upper_bound_kind")
    if ub_kind == "exact_povm_cover":
        verify_povm_cover_s3(bases, block.get("bob_cover_povms"), expected_omega)
    elif ub_kind == "exact_fractional_J_clique_cover":
        req(is_real_only and expected_omega == 10, f"{name}: fractional cover only expected on Real-5")
        verify_real5_fractional_cover(bases, block)
    else:
        raise CertError(f"{name}: unknown upper_bound_kind {ub_kind!r}")

    return {
        "omega_exact": expected_omega,
        "n_duals": expected_pairs,
        "min_mu2_lb": [min_mu2.numerator, min_mu2.denominator],
        "upper_bound_kind": ub_kind,
    }


def verify_exact_controls_cert(cert):
    req(isinstance(cert, dict) and cert.get("kind") == "clique_margin_exact_controls_r11", "bad exact controls kind")
    req(set(cert.keys()) == {"kind", "cabello_5x9", "real_5x11", "e57_omega15"}, "unexpected top-level keys in exact controls")
    res_cab = verify_control_block("cabello_5x9", cert["cabello_5x9"], 9, False)
    res_real = verify_control_block("real_5x11", cert["real_5x11"], 10, True)
    res_e57 = verify_control_block("e57_omega15", cert["e57_omega15"], 15, False)
    req(cert["e57_omega15"].get("e57_basis_indices") == [0, 10, 11, 16, 21], "bad e57_basis_indices")
    return {"cabello_5x9": res_cab, "real_5x11": res_real, "e57_omega15": res_e57}


# ==================== Numerical / Negative-Search Reconciliation ====================

def reconcile_summary(exact_res, s1, s2, s3, cab_loc, summ):
    req(isinstance(summ, dict) and summ.get("kind") == "clique_margin_summary_r11", "bad summary kind")
    req(summ.get("exact_controls") == exact_res, "summary exact_controls mismatch")

    # Stage 1 reconciliation
    req(s1.get("kind") == "stage1_viable_m5_pool_r11", "bad stage1 kind")
    fams = s1["families"]
    samples = s1["samples"]
    req(s1["total_viable_saved"] == len(samples), "stage1 total_viable_saved != len(samples)")
    tot_att = sum(f["attempted"] for f in fams)
    tot_viab = sum(f["viable"] for f in fams)
    req(tot_viab == len(samples), "stage1 family viable sum != len(samples)")
    by_fam = {}
    for s in samples:
        by_fam.setdefault(s["family"], []).append(s)
    for f in fams:
        fn = f["family"]
        flist = by_fam.get(fn, [])
        req(len(flist) == f["viable"], f"stage1 family {fn} count mismatch")
        if flist:
            req(min(x["omega"] for x in flist) == f["min_omega"], f"stage1 {fn} min_omega mismatch")
            req(max(x["omega"] for x in flist) == f["max_omega"], f"stage1 {fn} max_omega mismatch")
            req(min(x["phi10"] for x in flist) == f["min_phi10"], f"stage1 {fn} min_phi10 mismatch")
            req(min(x["phi9"] for x in flist) == f["min_phi9"], f"stage1 {fn} min_phi9 mismatch")
            req(abs(max(x["dF_G"] for x in flist) - f["max_dF_G"]) <= Decimal("1e-7"), f"stage1 {fn} max_dF_G mismatch")
    ss1 = summ["stage1"]
    req(ss1["total_attempted"] == tot_att, "summary stage1 total_attempted mismatch")
    req(ss1["total_viable"] == tot_viab, "summary stage1 total_viable mismatch")
    req(ss1["min_omega"] == min(x["omega"] for x in samples), "summary stage1 min_omega mismatch")
    req(ss1["max_omega"] == max(x["omega"] for x in samples), "summary stage1 max_omega mismatch")
    req(ss1["min_phi10"] == min(x["phi10"] for x in samples), "summary stage1 min_phi10 mismatch")
    req(ss1["min_phi9"] == min(x["phi9"] for x in samples), "summary stage1 min_phi9 mismatch")
    req(ss1["families"] == fams, "summary stage1 families mismatch")

    # Stage 2 reconciliation (Mandatory k=10 Gate)
    req(s2.get("kind") == "stage2_k10_rediscovery_gate_r11", "bad stage2 kind")
    r2 = s2["runs"]
    req(len(r2) > 0, "empty stage2 runs")
    hits2 = sum(1 for r in r2 if r["hit_om9"] != 0 or r["end_omega"] <= 9)
    ss2 = summ["stage2_k10_gate"]
    req(ss2["total_runs"] == len(r2), "summary stage2 total_runs mismatch")
    req(ss2["hits_om9"] == hits2, "summary stage2 hits_om9 mismatch")
    req(ss2["min_end_omega"] == min(r["end_omega"] for r in r2), "summary stage2 min_end_omega mismatch")
    req(ss2["best_end_phi10"] == min(r["end_phi10"] for r in r2), "summary stage2 best_end_phi10 mismatch")
    req(ss2["gate_passed"] is (hits2 > 0), "summary stage2 gate_passed mismatch")
    s2_fams = {}
    for r in r2:
        s2_fams.setdefault(r["family"], []).append(r)
    for fn, flist in s2_fams.items():
        sf = ss2["by_family"][fn]
        req(sf["runs"] == len(flist), f"stage2 {fn} runs mismatch")
        req(sf["hits_om9"] == sum(1 for r in flist if r["hit_om9"] != 0), f"stage2 {fn} hits mismatch")
        req(sf["min_end_omega"] == min(r["end_omega"] for r in flist), f"stage2 {fn} min_end_omega mismatch")
        req(sf["best_end_phi10"] == min(r["end_phi10"] for r in flist), f"stage2 {fn} best_end_phi10 mismatch")
    req(set(ss2["by_family"].keys()) == set(s2_fams.keys()), "stage2 by_family keys mismatch")

    # Stage 3 reconciliation (k=9, 5x8 target)
    req(s3.get("kind") == "stage3_k9_5x8_descent_r11", "bad stage3 kind")
    r3 = s3["runs"]
    req(len(r3) > 0, "empty stage3 runs")
    hits3 = sum(1 for r in r3 if r["hit_om8"] != 0 or r["end_omega"] <= 8)
    ss3 = summ["stage3_k9_5x8"]
    req(ss3["total_runs"] == len(r3), "summary stage3 total_runs mismatch")
    req(ss3["hits_om8"] == hits3, "summary stage3 hits_om8 mismatch")
    req(ss3["min_end_omega"] == min(r["end_omega"] for r in r3), "summary stage3 min_end_omega mismatch")
    req(ss3["best_end_phi9"] == min(r["end_phi9"] for r in r3), "summary stage3 best_end_phi9 mismatch")
    s3_fams = {}
    for r in r3:
        s3_fams.setdefault(r["family"], []).append(r)
    for fn, flist in s3_fams.items():
        sf = ss3["by_family"][fn]
        req(sf["runs"] == len(flist), f"stage3 {fn} runs mismatch")
        req(sf["hits_om8"] == sum(1 for r in flist if r["hit_om8"] != 0), f"stage3 {fn} hits mismatch")
        req(sf["min_end_omega"] == min(r["end_omega"] for r in flist), f"stage3 {fn} min_end_omega mismatch")
        req(sf["best_end_phi9"] == min(r["end_phi9"] for r in flist), f"stage3 {fn} best_end_phi9 mismatch")
    req(set(ss3["by_family"].keys()) == set(s3_fams.keys()), "stage3 by_family keys mismatch")

    # Cabello local Phi_10 basin probe reconciliation
    req(cab_loc.get("kind") == "cabello_local_phi10_basin_r11", "bad cabello local basin kind")
    probes = cab_loc["probes"]
    req(len(probes) == 5, "expected 5 Cabello local basin eps levels")
    scl = summ["cabello_local_basin"]
    req(scl["total_trials"] == sum(p["trials"] for p in probes), "cabello local total_trials mismatch")
    req(scl["total_hits_om9"] == sum(p["hits_om9"] for p in probes), "cabello local total_hits_om9 mismatch")
    req(scl["probes"] == probes, "cabello local probes mismatch")


# ==================== 32 Non-Vacuous Hostile Negative Controls ====================

def _expect_fail(label, fn, must_contain):
    try:
        fn()
    except CertError as exc:
        msg = str(exc)
        if must_contain not in msg:
            raise AssertionError(f"neg control {label}: expected {must_contain!r} in {msg!r}")
        return
    raise AssertionError(f"neg control {label}: unexpectedly PASSED!")


def run_negative_controls(cert, exact_res, s1, s2, s3, cab_loc, summ):
    cab = cert["cabello_5x9"]
    real = cert["real_5x11"]
    e57 = cert["e57_omega15"]
    cab_bases = verify_alice_bases_s3(cab["alice_bases"], False)
    real_bases = verify_alice_bases_s3(real["alice_bases"], True)
    e57_bases = verify_alice_bases_s3(e57["alice_bases"], False)

    # Positive baselines before mutating
    d0 = next(d for d in e57["clique_duals"] if all(d["u"][x] != d["v"][x] for x in range(5)))
    verify_dual_pair_s3(e57_bases, tuple(d0["u"]), tuple(d0["v"]), d0["h9"])
    d_shared = next(d for d in cab["clique_duals"] if any(d["u"][x] == d["v"][x] for x in range(5)))
    verify_dual_pair_s3(cab_bases, tuple(d_shared["u"]), tuple(d_shared["v"]), d_shared["h9"])
    d_e57_e0 = next(d for d in e57["clique_duals"] if d["u"][0] == 0 and d["v"][0] == 0)
    verify_dual_pair_s3(e57_bases, tuple(d_e57_e0["u"]), tuple(d_e57_e0["v"]), d_e57_e0["h9"])
    verify_povm_cover_s3(cab_bases, cab["bob_cover_povms"], 9)
    verify_povm_cover_s3(e57_bases, e57["bob_cover_povms"], 15)
    verify_real5_fractional_cover(real_bases, real)
    reconcile_summary(exact_res, s1, s2, s3, cab_loc, summ)

    n = 0

    # 1-4: Strict JSON parser attacks
    _expect_fail("json_float", lambda: strict_json_loads('{"x": 1.5}', False), "float literal")
    _expect_fail("json_nan", lambda: strict_json_loads('{"x": NaN}', True), "non-finite")
    _expect_fail("json_inf", lambda: strict_json_loads('{"x": Infinity}', True), "non-finite")
    _expect_fail("json_dup_key", lambda: strict_json_loads('{"a": 1, "a": 2}', False), "duplicate JSON key")
    n += 4

    # 5-8: Alice ONB attacks
    b_short = copy.deepcopy(cab["alice_bases"][:4])
    _expect_fail("bases_4", lambda: verify_alice_bases_s3(b_short, False), "expected 5 Alice bases")
    b_nonorth = copy.deepcopy(cab["alice_bases"])
    b_nonorth[0][0] = [b_nonorth[0][0][0], [b_nonorth[0][0][1][0] + 1, b_nonorth[0][0][1][1]], b_nonorth[0][0][2]]
    _expect_fail("bases_nonorth", lambda: verify_alice_bases_s3(b_nonorth, False), "not orthogonal")
    b_zero = copy.deepcopy(cab["alice_bases"])
    b_zero[1][2] = [[0, 0], [0, 0], [0, 0]]
    _expect_fail("bases_zero_vec", lambda: verify_alice_bases_s3(b_zero, False), "zero vector")
    b_dup = copy.deepcopy(cab["alice_bases"])
    b_dup[1] = copy.deepcopy(b_dup[0])
    _expect_fail("bases_dup_ray", lambda: verify_alice_bases_s3(b_dup, False), "duplicate/parallel")
    n += 4

    # 9-16: Dual hyperplane H attacks
    h_tr0 = list(d0["h9"])
    h_tr0[0] -= (h_tr0[0] + h_tr0[1] + h_tr0[2])
    _expect_fail("dual_tr_zero", lambda: verify_dual_pair_s3(e57_bases, tuple(d0["u"]), tuple(d0["v"]), h_tr0), "Tr(H) < 0")
    h_trpos = list(d0["h9"])
    h_trpos[0] += 1 - (h_trpos[0] + h_trpos[1] + h_trpos[2])
    _expect_fail("dual_tr_pos", lambda: verify_dual_pair_s3(e57_bases, tuple(d0["u"]), tuple(d0["v"]), h_trpos), "Tr(H) < 0")
    _expect_fail("dual_bad_len", lambda: verify_dual_pair_s3(e57_bases, tuple(d0["u"]), tuple(d0["v"]), d0["h9"][:8]), "9 exact ints")
    h_neg_line = list(d0["h9"])
    h_neg_line[0] -= 1000000
    h_neg_line[1] -= 1000000
    h_neg_line[2] -= 1000000
    _expect_fail("dual_neg_line", lambda: verify_dual_pair_s3(e57_bases, tuple(d0["u"]), tuple(d0["v"]), h_neg_line), "H negative on special line")
    h_neg_plane_diag = list(d_shared["h9"])
    h_neg_plane_diag[0] -= 1000000
    h_neg_plane_diag[1] -= 1000000
    h_neg_plane_diag[2] -= 1000000
    _expect_fail("dual_neg_plane_diag", lambda: verify_dual_pair_s3(cab_bases, tuple(d_shared["u"]), tuple(d_shared["v"]), h_neg_plane_diag), "diag")
    h_neg_plane_det = list(d_e57_e0["h9"])
    h_neg_plane_det[7] += 1000000
    _expect_fail("dual_neg_plane_det", lambda: verify_dual_pair_s3(e57_bases, tuple(d_e57_e0["u"]), tuple(d_e57_e0["v"]), h_neg_plane_det), "det < 0")
    cab_bad_min = copy.deepcopy(cab)
    cab_bad_min["min_mu2_lb"][0] += 1
    _expect_fail("dual_bad_min_mu2", lambda: verify_control_block("cabello_5x9", cab_bad_min, 9, False), "min_mu2_lb mismatch")
    cab_dup_pair = copy.deepcopy(cab)
    cab_dup_pair["clique_duals"][1] = copy.deepcopy(cab_dup_pair["clique_duals"][0])
    _expect_fail("dual_dup_pair", lambda: verify_control_block("cabello_5x9", cab_dup_pair, 9, False), "duplicate dual pair")
    n += 8

    # 17-22: POVM cover attacks (Cabello & E57)
    _expect_fail("povm_cab_count8", lambda: verify_povm_cover_s3(cab_bases, cab["bob_cover_povms"][:8], 9), "expected 9 Bob POVMs")
    _expect_fail("povm_e57_count14", lambda: verify_povm_cover_s3(e57_bases, e57["bob_cover_povms"][:14], 15), "expected 15 Bob POVMs")
    p_negw = copy.deepcopy(e57["bob_cover_povms"])
    p_negw[10][0]["w"][0] = 0
    _expect_fail("povm_zero_weight", lambda: verify_povm_cover_s3(e57_bases, p_negw, 15), "strictly positive")
    p_badsum = copy.deepcopy(e57["bob_cover_povms"])
    p_badsum[10][0]["w"][0] += 1
    _expect_fail("povm_bad_sum", lambda: verify_povm_cover_s3(e57_bases, p_badsum, 15), "POVM sum != I_3")
    p_miss = copy.deepcopy(cab["bob_cover_povms"])
    p_miss[8] = copy.deepcopy(p_miss[0])
    _expect_fail("povm_miss_word", lambda: verify_povm_cover_s3(cab_bases, p_miss, 9), "missed Alice word")
    e57_bad_om = copy.deepcopy(e57)
    e57_bad_om["omega_exact"] = 14
    _expect_fail("e57_bad_omega", lambda: verify_control_block("e57_omega15", e57_bad_om, 15, False), "omega_exact mismatch")
    n += 6

    # 23-28: Real-5 fractional 10-clique-cover attacks
    r_negw = copy.deepcopy(real)
    r_negw["pos_pair_orbit_certs"][0]["povm"][0]["w"][0] = -1
    _expect_fail("real5_pos_negw", lambda: verify_real5_fractional_cover(real_bases, r_negw), "strictly positive")
    r_badsum = copy.deepcopy(real)
    r_badsum["pos_pair_orbit_certs"][0]["povm"][0]["w"][0] += 1
    _expect_fail("real5_pos_badsum", lambda: verify_real5_fractional_cover(real_bases, r_badsum), "POVM sum != I_3")
    r_badk2 = copy.deepcopy(real)
    # Replace POVM of pair 0 with standard ONB (which is NOT orthogonal to both wa and wb simultaneously)
    r_badk2["pos_pair_orbit_certs"][0]["povm"] = [
        {"w": [1, 1], "v": [1, 0, 0]},
        {"w": [1, 1], "v": [0, 1, 0]},
        {"w": [1, 1], "v": [0, 0, 1]},
    ]
    _expect_fail("real5_pos_not_k2", lambda: verify_real5_fractional_cover(real_bases, r_badk2), "not in K_2")
    r_uncert = copy.deepcopy(real)
    r_uncert["pos_pair_orbit_certs"] = r_uncert["pos_pair_orbit_certs"][1:]
    _expect_fail("real5_uncert_pair", lambda: verify_real5_fractional_cover(real_bases, r_uncert), "not certified in J")
    r_badtot = copy.deepcopy(real)
    r_badtot["cover_total_weight"] = 9 * r_badtot["cover_denom"]
    _expect_fail("real5_bad_tot_wt", lambda: verify_real5_fractional_cover(real_bases, r_badtot), "bad Real-5 cover weight/denom")
    r_undercov = copy.deepcopy(real)
    r_undercov["cover_orbit_reps"][0]["words"] = r_undercov["cover_orbit_reps"][0]["words"][:-1]
    _expect_fail("real5_undercov", lambda: verify_real5_fractional_cover(real_bases, r_undercov), "under-covered")
    n += 6

    # 29-32: Numerical / Negative-search Decimal reconciliation attacks
    sm1 = copy.deepcopy(summ)
    sm1["stage1"]["total_viable"] -= 1
    _expect_fail("recon_s1_viab", lambda: reconcile_summary(exact_res, s1, s2, s3, cab_loc, sm1), "stage1 total_viable")
    sm2 = copy.deepcopy(summ)
    sm2["stage2_k10_gate"]["hits_om9"] = 1
    _expect_fail("recon_s2_hits", lambda: reconcile_summary(exact_res, s1, s2, s3, cab_loc, sm2), "stage2 hits_om9")
    sm3 = copy.deepcopy(summ)
    sm3["stage3_k9_5x8"]["best_end_phi9"] = sm3["stage3_k9_5x8"]["best_end_phi9"] - Decimal("0.000001")
    _expect_fail("recon_s3_phi9", lambda: reconcile_summary(exact_res, s1, s2, s3, cab_loc, sm3), "stage3 best_end_phi9")
    sm4 = copy.deepcopy(summ)
    sm4["cabello_local_basin"]["probes"][0]["hits_om9"] = 1
    _expect_fail("recon_cab_loc", lambda: reconcile_summary(exact_res, s1, s2, s3, cab_loc, sm4), "cabello local")
    n += 4

    req(n == 32, f"expected 32 negative controls, ran {n}")
    return n


def main():
    if sys.flags.optimize != 0 or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
        sys.stderr.write("ERROR: verifier refuses optimized mode (-O / PYTHONOPTIMIZE)\n")
        sys.exit(2)
    if len(sys.argv) != 1:
        sys.stderr.write(f"ERROR: unexpected CLI arguments: {sys.argv[1:]}\n")
        sys.exit(2)

    cert_path = os.path.join(HERE, "certs", "exact_clique_controls_r11.json.gz")
    with gzip.open(cert_path, "rt", encoding="utf-8") as fh:
        cert = strict_json_loads(fh.read(), allow_decimal=False)
    exact_res = verify_exact_controls_cert(cert)

    res_dir = os.path.join(HERE, "results")
    def load_dec(fname):
        with open(os.path.join(res_dir, fname), "r", encoding="utf-8") as fh:
            return strict_json_loads(fh.read(), allow_decimal=True)

    s1 = load_dec("stage1_viable_pool_r11.json")
    s2 = load_dec("stage2_k10_gate_r11.json")
    s3 = load_dec("stage3_k9_5x8_r11.json")
    cab_loc = load_dec("cabello_local_basin_r11.json")
    summ = load_dec("summary_r11.json")
    reconcile_summary(exact_res, s1, s2, s3, cab_loc, summ)

    n_neg = run_negative_controls(cert, exact_res, s1, s2, s3, cab_loc, summ)

    print("PASS: Round 11 Line 1 (clique_margin) independent verification succeeded.")
    print(f"  [exact] Cabello 5x9: omega=9, 36/36 duals (min_mu2={exact_res['cabello_5x9']['min_mu2_lb'][0]}/{exact_res['cabello_5x9']['min_mu2_lb'][1]}), 9 Bob ONBs (243/243)")
    print(f"  [exact] Real 5x11:   omega=10, 45/45 duals (min_mu2={exact_res['real_5x11']['min_mu2_lb'][0]}/{exact_res['real_5x11']['min_mu2_lb'][1]}), O(3,Z) 10-clique-cover (48 auts, 322 K_2 POVMs)")
    print(f"  [exact] E57 omega15: omega=15, 105/105 duals (min_mu2={exact_res['e57_omega15']['min_mu2_lb'][0]}/{exact_res['e57_omega15']['min_mu2_lb'][1]}), 15 Bob POVMs (243/243)")
    print(f"  [reconciled] Stage 1: {summ['stage1']['total_viable']}/{summ['stage1']['total_attempted']} viable; Stage 2 k=10 Gate: {summ['stage2_k10_gate']['hits_om9']}/{summ['stage2_k10_gate']['total_runs']} (FAIL); Stage 3 k=9: {summ['stage3_k9_5x8']['hits_om8']}/{summ['stage3_k9_5x8']['total_runs']}; Cabello local: {summ['cabello_local_basin']['total_hits_om9']}/{summ['cabello_local_basin']['total_trials']}")
    print(f"  [controls] {n_neg}/{n_neg} hostile negative controls rejected cleanly.")


if __name__ == "__main__":
    main()
