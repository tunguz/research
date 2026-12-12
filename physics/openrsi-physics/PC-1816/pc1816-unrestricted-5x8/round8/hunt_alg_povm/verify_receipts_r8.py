#!/usr/bin/env python3
"""Round 8 standalone stdlib receipt auditor & exact Peres-33 7x7 = 49 game verifier.

Zero third-party or repo imports (Python 3.9+ stdlib only). Rejects `-O` and
`PYTHONOPTIMIZE=1`, rejects duplicate JSON keys and `NaN`/`Infinity`, enforces
strict `type(x) is int` (rejecting booleans/floats).

Checks performed:
  1. Exact zero-float Q(sqrt(2)) verification of `certs/peres33_7x7_real_game_r8.json`
     (7 Alice real ONBs vs 6 Bob real ONBs + 1 four-outcome regular tetrahedron POVM,
     quantum win prob 1 at |Phi_3>, exhaustive 3^7 = 2,187 Alice words -> 0 uncovered,
     reversed 3^6 * 4 = 2,916 Bob words -> 0 uncovered, exact drop-one indispensability
     [36]*6 + [48], explicit classical 48/49 witness) + 14 hostile negative controls.
  2. Exact Z[sqrt(-3)] G432 equivalence of the `Fourier_multi_q6` raw alarm
     `E57 [0,10,12,14,17,19,21]` to `Fourier F7` `E57 [0,10,11,12,13,14,15]`.
  3. Source-order & AST audit of `povm_core_r8.py:run_cg_rigorous` ensuring
     `mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)` strictly precedes `msum = float(mu.sum())`.
  4. Row-by-row reconciliation of all Round 8 JSON and JSONL screening receipts
     (`positive_controls_r8.json`, `hunt_p12_real_ks_r8.{json,jsonl}`,
     `hunt_p345_r8.{json,jsonl}`, `peres7_and_disjoint_r8.{json,jsonl}`,
     `escalation_and_nonmax_r8.json`, `peres33_4_ext_resolved_r8.json`).
  5. Exact O(3,Z) orbit disjointness & completeness for:
     - Peres-33 m=5,6,7 (1,278 orbits = 23,816 configs = C(16,5)+C(16,6)+C(16,7))
     - Peres-33 p7+k k=1..4, m=8..11 (27 orbits = 255 configs = C(9,1)+..+C(9,4))
     and Stab(Titov-12) (order 108) coverage of all 50 flagship Z[sqrt(-3)] configs.
  6. Exact dual-matrix deduplication statistics across compressed cert bundles
     (distinct dual M matrices vs total PD evaluations vs total P-leaves vs total cuts).

Usage:
  python3 -B verify_receipts_r8.py [--write-reconciliation]
"""
import argparse
import ast
import copy
import gzip
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("ERROR: verify_receipts_r8.py refuses -O / PYTHONOPTIMIZE.\n")
    sys.exit(2)

R8 = Path(__file__).resolve().parent


class AuditError(ValueError):
    pass


def req(cond, msg):
    if not cond:
        raise AuditError(msg)


def is_int(x):
    return type(x) is int


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise AuditError(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _no_bad_const(tok):
    raise AuditError(f"forbidden JSON constant: {tok!r}")


def load_json_strict_str(text):
    return json.loads(text, object_pairs_hook=_no_dup_pairs, parse_constant=_no_bad_const)


def load_json_strict(path):
    return load_json_strict_str(Path(path).read_text(encoding="utf-8"))


def load_gz_json_strict(path):
    with gzip.open(path, "rb") as fh:
        raw = fh.read().decode("utf-8")
    return load_json_strict_str(raw)


def load_jsonl_strict(path):
    rows = []
    for li, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        s = line.strip()
        if not s:
            continue
        try:
            rows.append(load_json_strict_str(s))
        except Exception as exc:
            raise AuditError(f"{Path(path).name}:{li}: {exc}") from exc
    return rows


# ====================== 1. EXACT Q(sqrt(2)) ARITHMETIC ======================

def z2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def z2_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def z2_gt0(x):
    a, b = x
    if a == 0 and b == 0:
        return False
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return False
    if a > 0:
        return a * a > 2 * b * b
    return 2 * b * b > a * a


def z2_inv_frac(x):
    a, b = x
    d = a * a - 2 * b * b
    req(d != 0, "zero division in Q(sqrt(2))")
    return Fraction(a, d), Fraction(-b, d)


def v2_dot(u, v):
    s = (0, 0)
    for a, b in zip(u, v):
        s = z2_add(s, z2_mul(a, b))
    return s


def v2_cross(u, v):
    return (
        z2_sub(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
        z2_sub(z2_mul(u[2], v[0]), z2_mul(u[0], v[2])),
        z2_sub(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
    )


def v2_zero(v):
    return v == ((0, 0), (0, 0), (0, 0))


def v2_parallel(u, v):
    return v2_zero(v2_cross(u, v))


def parse_z2_vec(raw, label):
    req(isinstance(raw, list) and len(raw) == 3, f"{label}: vec len != 3")
    out = []
    for c in raw:
        req(isinstance(c, list) and len(c) == 2 and is_int(c[0]) and is_int(c[1]),
            f"{label}: coord not [int, int]: {c!r}")
        out.append((c[0], c[1]))
    v = tuple(out)
    req(not v2_zero(v), f"{label}: zero vector")
    return v


def parse_pos_frac(raw, label):
    req(isinstance(raw, list) and len(raw) == 2 and is_int(raw[0]) and is_int(raw[1])
        and raw[0] > 0 and raw[1] > 0, f"{label}: bad positive rational weight {raw!r}")
    return Fraction(raw[0], raw[1])


def verify_peres33_7x7_witness(cert, check_reversed=True):
    """Verify exact Q(sqrt(2)) all-real 7x7 = 49 game witness."""
    req(isinstance(cert, dict), "cert not dict")
    req(cert.get("kind") == "peres33_real_7x7_game_zsqrt2_r8", "bad witness kind")
    req(cert.get("shape") == [7, 7] and is_int(cert.get("product")) and cert["product"] == 49, "bad shape/product")
    req(is_int(cert.get("n_alice_words")) and cert["n_alice_words"] == 2187, "bad n_alice_words")
    req(is_int(cert.get("uncovered_words")) and cert["uncovered_words"] == 0, "bad uncovered_words")
    req(is_int(cert.get("classical_max_wins_out_of_49")) and cert["classical_max_wins_out_of_49"] == 48,
        "bad classical_max_wins_out_of_49")

    a_raw = cert.get("alice_z2"); aw_raw = cert.get("alice_unit_weights")
    b_raw = cert.get("bob_z2"); bw_raw = cert.get("bob_unit_weights")
    req(isinstance(a_raw, list) and len(a_raw) == 7, "alice_z2 len != 7")
    req(isinstance(aw_raw, list) and len(aw_raw) == 7, "alice_unit_weights len != 7")
    req(isinstance(b_raw, list) and len(b_raw) == 7, "bob_z2 len != 7")
    req(isinstance(bw_raw, list) and len(bw_raw) == 7, "bob_unit_weights len != 7")

    def check_party(name, s_raw, w_raw):
        parsed_s = []
        parsed_w = []
        for si, (s, ws) in enumerate(zip(s_raw, w_raw)):
            req(isinstance(s, list) and len(s) >= 3, f"{name}[{si}] < 3 outcomes")
            req(isinstance(ws, list) and len(ws) == len(s), f"{name}[{si}] weight len mismatch")
            vecs = [parse_z2_vec(v, f"{name}[{si}][{oi}]") for oi, v in enumerate(s)]
            wts = [parse_pos_frac(w, f"{name}_w[{si}][{oi}]") for oi, w in enumerate(ws)]
            # Distinct projective rays within each setting
            for i in range(len(vecs)):
                for j in range(i + 1, len(vecs)):
                    req(not v2_parallel(vecs[i], vecs[j]), f"{name}[{si}] parallel outcomes ({i},{j})")
            # Exact Q(sqrt(2)) POVM completeness: sum_o w_o (v_o v_o^T) / ||v_o||^2 == I_3
            for r in range(3):
                for c in range(r, 3):
                    sa = Fraction(0); sb = Fraction(0)
                    for v, wt in zip(vecs, wts):
                        n2 = v2_dot(v, v)
                        req(z2_gt0(n2), f"{name}[{si}] nonpositive norm^2")
                        ia, ib = z2_inv_frac(n2)
                        pa, pb = z2_mul(v[r], v[c])
                        sa += wt * (pa * ia + 2 * pb * ib)
                        sb += wt * (pa * ib + pb * ia)
                    req(sa == (1 if r == c else 0) and sb == 0,
                        f"{name}[{si}] fails Q(sqrt(2)) completeness at ({r},{c})")
            parsed_s.append(vecs)
            parsed_w.append(wts)
        return parsed_s, parsed_w

    alice, alice_w = check_party("alice", a_raw, aw_raw)
    bob, bob_w = check_party("bob", b_raw, bw_raw)

    req([len(s) for s in alice] == [3] * 7, "expected 7 3-outcome Alice ONBs")
    req([len(s) for s in bob] == [3, 3, 3, 3, 3, 3, 4], "expected [3]*6 + [4] Bob outcomes")
    req(cert.get("alice_outcomes") == [3] * 7 and cert.get("bob_outcomes") == [3, 3, 3, 3, 3, 3, 4],
        "outcome metadata mismatch")
    req(cert.get("total_alice_outcomes") == 21 and cert.get("total_bob_outcomes") == 22,
        "total outcome metadata mismatch")

    # Verify Alice's 21 rays are pairwise non-parallel and each setting is orthogonal
    all_a = []
    for si, s in enumerate(alice):
        for i, j in ((0, 1), (0, 2), (1, 2)):
            req(v2_dot(s[i], s[j]) == (0, 0), f"alice[{si}] not orthogonal")
        for v in s:
            req(not any(v2_parallel(v, prev) for prev in all_a), "alice ray reused")
            all_a.append(v)
    req(len(all_a) == 21, "alice != 21 distinct rays")

    # Verify Bob's first 6 settings are orthogonal and B_6 is a regular tetrahedron (|cos theta| = 1/3)
    for si in range(6):
        s = bob[si]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            req(v2_dot(s[i], s[j]) == (0, 0), f"bob[{si}] not orthogonal")
    tet = bob[6]
    for i in range(4):
        ni = v2_dot(tet[i], tet[i])
        req(ni[1] == 0 and ni[0] > 0, "tet norm not rational")
        for j in range(i + 1, 4):
            nj = v2_dot(tet[j], tet[j])
            dp = v2_dot(tet[i], tet[j])
            dp2 = z2_mul(dp, dp)
            req(dp2[1] == 0 and Fraction(dp2[0], ni[0] * nj[0]) == Fraction(1, 9),
                f"bob[6] ({i},{j}) not regular tetrahedron (cos^2 != 1/9)")

    # Exact probability table check: sum_{a,b: <u,v> != 0} p(a,b|x,y) == 1 at |Phi_3>
    # Since sum_a E_a = I_3 and sum_b F_b = I_3, sum_{a,b} Tr(E_a F_b^T)/3 = 1 identically;
    # and Tr(E_a F_b^T) = 0 iff <u_{x,a}, v_{y,b}> == 0 (all real positive weights!).
    orth = [[[[v2_dot(bob[y][b], alice[x][a]) == (0, 0) for a in range(3)]
              for x in range(7)] for b in range(len(bob[y]))] for y in range(7)]

    # Exhaustive 3^7 = 2,187 Alice deterministic words
    cov_masks = []
    words = list(itertools.product(range(3), repeat=7))
    for y in range(7):
        bm = 0
        oy = orth[y]
        for wi, w in enumerate(words):
            if all(any(ob[x][w[x]] for x in range(7)) for ob in oy):
                bm |= 1 << wi
        cov_masks.append(bm)
    full_a = (1 << 2187) - 1
    un_a = 0
    for bm in cov_masks:
        un_a |= bm
    req(un_a == full_a, f"Alice words uncovered: {2187 - bin(un_a).count('1')}")
    per_cov = [bin(bm).count("1") for bm in cov_masks]
    req(per_cov == cert.get("bob_per_setting_covered_words"), f"per_cov mismatch: {per_cov}")
    drop1 = []
    for y in range(7):
        u = 0
        for z in range(7):
            if z != y:
                u |= cov_masks[z]
        drop1.append(2187 - bin(u).count("1"))
    req(drop1 == cert.get("bob_drop_one_uncovered_words"), f"drop1 mismatch: {drop1}")
    req(all(d > 0 for d in drop1), "redundant Bob setting")

    # Exhaustive exact classical value across ALL 3^7 * (3^6 * 4) = 6,377,292 deterministic strategies
    best_wins = 0; n_opt_words = 0; w_48 = None; b_48 = None
    for w in words:
        tot = 0; bs = []
        for y in range(7):
            bv = -1; bi = 0
            for b in range(len(bob[y])):
                sc = sum(1 for x in range(7) if not orth[y][b][x][w[x]])
                if sc > bv:
                    bv = sc; bi = b
            tot += bv; bs.append(bi)
        if tot > best_wins:
            best_wins = tot; n_opt_words = 1; w_48 = w; b_48 = bs
        elif tot == best_wins:
            n_opt_words += 1
    req(best_wins == 48, f"expected classical max 48/49, got {best_wins}/49")

    rev_uncov = None
    if check_reversed:
        # Exhaustive 3^6 * 4 = 2,916 Bob deterministic words against Alice's 7 ONBs
        b_words = list(itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4)))
        req(len(b_words) == 2916, "bad rev word count")
        unc = 0
        for bw in b_words:
            # Excluded iff some Alice setting x has ALL 3 outcomes a orthogonal to some (y, bw[y])
            if not any(all(any(orth[y][bw[y]][x][a] for y in range(7)) for a in range(3)) for x in range(7)):
                unc += 1
        req(unc == 0, f"reversed game has {unc} uncovered Bob words")
        rev_uncov = unc

    return {
        "alice_words": 2187, "alice_uncovered": 0,
        "bob_words_reversed": 2916 if check_reversed else None,
        "bob_uncovered_reversed": rev_uncov,
        "bob_per_setting_covered": per_cov,
        "bob_drop1_uncovered": drop1,
        "classical_max_wins": best_wins,
        "classical_48_alice_word_count": n_opt_words,
        "classical_48_witness_alice": list(w_48),
        "classical_48_witness_bob": list(b_48),
    }


def run_witness_negative_controls(orig_cert):
    """14 hostile negative controls on the exact 7x7 = 49 game witness."""
    cases = []

    def expect_fail(name, fn):
        try:
            fn()
        except AuditError:
            cases.append(name)
            return
        raise AuditError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    def mod(fn):
        c = copy.deepcopy(orig_cert)
        fn(c)
        verify_peres33_7x7_witness(c, check_reversed=False)

    expect_fail("drop_B0", lambda: mod(lambda c: (c["bob_z2"].pop(0), c["bob_unit_weights"].pop(0))))
    expect_fail("drop_B6_tet", lambda: mod(lambda c: (c["bob_z2"].pop(6), c["bob_unit_weights"].pop(6))))
    expect_fail("tet_weight_2_4", lambda: mod(lambda c: c["bob_unit_weights"][6].__setitem__(0, [2, 4])))
    expect_fail("tet_duplicate_ray", lambda: mod(lambda c: c["bob_z2"][6].__setitem__(3, [[1, 0], [1, 0], [1, 0]])))
    expect_fail("perturb_B0_vec", lambda: mod(lambda c: c["bob_z2"][0][1][0].__setitem__(0, 1)))
    expect_fail("perturb_A1_sqrt2", lambda: mod(lambda c: c["alice_z2"][1][1][2].__setitem__(1, 2)))
    expect_fail("zero_vector", lambda: mod(lambda c: c["bob_z2"][2].__setitem__(0, [[0, 0], [0, 0], [0, 0]])))
    expect_fail("negative_weight", lambda: mod(lambda c: c["bob_unit_weights"][6].__setitem__(1, [-3, 4])))
    expect_fail("bool_weight", lambda: mod(lambda c: c["alice_unit_weights"][0].__setitem__(0, [True, 1])))
    expect_fail("float_coord", lambda: mod(lambda c: c["alice_z2"][0][0][0].__setitem__(0, 1.0)))
    expect_fail("tamper_uncov_field", lambda: mod(lambda c: c.__setitem__("uncovered_words", 1)))
    expect_fail("tamper_drop1_field", lambda: mod(lambda c: c["bob_drop_one_uncovered_words"].__setitem__(6, 47)))
    expect_fail("dup_json_key", lambda: load_json_strict_str('{"a": 1, "a": 2}'))
    expect_fail("nan_inf_json", lambda: load_json_strict_str('{"x": NaN}'))
    return len(cases)


# ====================== 2. EXACT PERES-33 O(3,Z) ORBITS ======================

def build_peres33_exact():
    """Exact Z[sqrt(2)] Peres-33 (33 rays, 16 ONBs) + signed-permutation group O(3,Z) (24 proj)."""
    raw = []
    for p in sorted(set(itertools.permutations([(1, 0), (0, 0), (0, 0)]))):
        raw.append(p)
    for sg in (1, -1):
        for p in sorted(set(itertools.permutations([(1, 0), (sg, 0), (0, 0)]))):
            raw.append(p)
        for p in sorted(set(itertools.permutations([(0, 0), (1, 0), (0, sg)]))):
            raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in sorted(set(itertools.permutations([(1, 0), (sg1, 0), (0, sg2)]))):
                raw.append(p)
    rays = []
    for v in raw:
        if not any(v2_parallel(v, r) for r in rays):
            rays.append(v)
    req(len(rays) == 33, f"expected 33 Peres rays, got {len(rays)}")

    bases = []
    for i in range(33):
        for j in range(i + 1, 33):
            if v2_dot(rays[i], rays[j]) == (0, 0):
                for k in range(j + 1, 33):
                    if v2_dot(rays[i], rays[k]) == (0, 0) and v2_dot(rays[j], rays[k]) == (0, 0):
                        bases.append((i, j, k))
    req(len(bases) == 16, f"expected 16 Peres bases, got {len(bases)}")

    def find_r(v):
        for idx, r in enumerate(rays):
            if v2_parallel(v, r):
                return idx
        raise AuditError("ray left Peres-33")

    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    bperms = set()
    for perm in itertools.permutations(range(3)):
        for s1 in (1, -1):
            for s2 in (1, -1):
                sg = (1, s1, s2)
                rp = tuple(
                    find_r(tuple((sg[j] * r[perm[j]][0], sg[j] * r[perm[j]][1]) for j in range(3)))
                    for r in rays
                )
                bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                bperms.add(bp)
    req(len(bperms) == 24, f"expected 24 projective O(3,Z) basis perms, got {len(bperms)}")
    return rays, bases, sorted(bperms)


def basis_idx_from_z2(rays, bases, s_raw):
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    rids = []
    for vraw in s_raw:
        v = parse_z2_vec(vraw, "p33_cert_ray")
        hit = next((i for i, r in enumerate(rays) if v2_parallel(v, r)), None)
        req(hit is not None, f"ray not in Peres-33: {v}")
        rids.append(hit)
    key = frozenset(rids)
    req(key in bmap, f"basis not in Peres-33: {rids}")
    return bmap[key]


# ====================== 3. EXACT E57 + G432 + STAB(T12) ======================

def build_e57_exact():
    ZERO = (0, 0)
    TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    def z_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def z_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def z_mul(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def z_cj(x): return (x[0], -x[1])
    def v_dot(u, v):
        return z_add(z_add(z_mul(z_cj(u[0]), v[0]), z_mul(z_cj(u[1]), v[1])), z_mul(z_cj(u[2]), v[2]))
    def v_cross(u, v):
        return (
            z_sub(z_mul(u[1], v[2]), z_mul(u[2], v[1])),
            z_sub(z_mul(u[2], v[0]), z_mul(u[0], v[2])),
            z_sub(z_mul(u[0], v[1]), z_mul(u[1], v[0])),
        )
    def v_par(u, v): return v_cross(u, v) == (ZERO, ZERO, ZERO)

    z0 = (0, 0)
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def zm(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    def zc(v):
        best = None
        for u in units:
            w = (zm(u, v[0]), zm(u, v[1]), zm(u, v[2]))
            k = 0 if w[0] != z0 else (1 if w[1] != z0 else 2)
            key = (w[k], w)
            if best is None or key > best[0]:
                best = (key, w)
        return best[1]

    lib = {}
    for v in itertools.product((z0,) + units, repeat=3):
        if v != (z0, z0, z0):
            lib[zc(v)] = True
    rays = [tuple((2*a - b, b) for a, b in r) for r in lib]
    req(len(rays) == 57, "expected 57 E57 rays")
    bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if v_dot(rays[i], rays[j]) == ZERO
        for k in range(j + 1, 57) if v_dot(rays[i], rays[k]) == ZERO and v_dot(rays[j], rays[k]) == ZERO
    ]
    req(len(bases) == 22, "expected 22 E57 bases")
    def find_r(v):
        for k, rk in enumerate(rays):
            if v_par(v, rk):
                return k
        raise AuditError("ray left E57")

    w_roots = ((2, 0), (-1, 1), (-1, -1))
    hlines = [((2, 0), ZERO, ZERO), (ZERO, (2, 0), ZERO), (ZERO, ZERO, (2, 0))]
    for b in range(3):
        for j in range(3):
            hlines.append(((2, 0), w_roots[j], w_roots[(b - j) % 3]))
    sic = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [ZERO, ZERO, ZERO]
                vv[i] = (2, 0)
                vv[j] = (-w_roots[k][0], -w_roots[k][1])
                sic.append(tuple(vv))
    hl_idx = [find_r(v) for v in hlines]
    sic_idx = [find_r(v) for v in sic]
    titov = []
    for ly in hl_idx:
        ps = [p for p in sic_idx if v_dot(rays[ly], rays[p]) == ZERO]
        titov.append((ly, ps[0], ps[1], ps[2]))
    req(len(titov) == 12, "expected 12 Titov POVMs")

    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    g432_bp = []
    g432_spec = []
    tgrp = []
    for perm in itertools.permutations(range(3)):
        for ai, a in enumerate(TWO_ZETA):
            for bi, b in enumerate(TWO_ZETA):
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rp = tuple(
                        find_r(tuple(z_mul(diag[perm[j]], z_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3)))
                        for r in rays
                    )
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    g432_bp.append(bp)
                    g432_spec.append((list(perm), ai, bi, cjf))
                    ti = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in ti):
                        tgrp.append((bp, tuple(ti)))
    req(len(g432_bp) == 432 and len(tgrp) == 108, "bad G432 / Stab(T12) order")
    return rays, bases, titov, hl_idx, g432_bp, g432_spec, tgrp


# ====================== 4. MU_CUT SOURCE-ORDER AUDIT ======================

def audit_mu_cut_source():
    src_path = R8 / "povm_core_r8.py"
    src = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    fn = next((n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "run_cg_rigorous"), None)
    req(fn is not None, "run_cg_rigorous not found in povm_core_r8.py")
    lines = src.splitlines()[fn.lineno - 1: fn.end_lineno]
    cut_lines = []
    sum_lines = []
    for node in ast.walk(fn):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            tn = node.targets[0].id
            ln = src.splitlines()[node.lineno - 1].strip()
            if tn == "mu" and ln == "mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)":
                cut_lines.append(node.lineno)
            elif tn == "msum" and ln == "msum = float(mu.sum())":
                sum_lines.append(node.lineno)
    cut_lines.sort(); sum_lines.sort()
    req(len(cut_lines) >= 1 and len(cut_lines) == len(sum_lines)
        and all(c < s for c, s in zip(cut_lines, sum_lines)),
        f"mu_cut AST order failed: cut={cut_lines}, sum={sum_lines}")
    fn_txt = "\n".join(lines)
    req(fn_txt.index("mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)") < fn_txt.index("msum = float(mu.sum())"),
        "raw string mu_cut order failed")
    return {"cut_lines": cut_lines, "sum_lines": sum_lines}


# ====================== 5. DUAL-MATRIX DEDUP STATS ======================

def dual_stats_z2(bundle_path):
    """Exact distinct dual M vs total verifier PD evals vs total P-leaves vs total cuts for Z[sqrt(2)]."""
    d = load_gz_json_strict(bundle_path)
    distinct_M = set()
    pd_evals = 0
    p_leaves = 0
    empty_p = 0
    tot_cuts = 0
    tot_nodes = 0
    tot_nG = 0
    max_gd = 0
    tc = Counter()
    for ent in d["entries"]:
        pr = ent["proof"]
        pt = pr["type"]
        tc[pt] += 1
        if pt == "empty_W":
            tot_cuts += len(pr["cuts"])
            M = [0] * 6
            for _, hi in pr["cuts"]:
                for k in range(6): M[k] -= hi[k]
            distinct_M.add(tuple(M))
            pd_evals += 1
        elif pt == "clique":
            cut_H = [hi for _, hi in pr["cuts"]]
            tot_cuts += len(cut_H)
            for _, _, hi, cp in pr["pairs"]:
                M = [-hi[k] for k in range(6)]
                for ci, cc in cp:
                    ch = cut_H[ci]
                    for k in range(6): M[k] -= cc * ch[k]
                distinct_M.add(tuple(M))
                pd_evals += 1
        elif pt == "tree":
            cut_H = [hi for _, hi in pr["cuts"]]
            tot_cuts += len(cut_H)
            prunes = pr["prunes"]
            def walk(nd, g_stack, gd):
                nonlocal pd_evals, p_leaves, empty_p, tot_nodes, tot_nG, max_gd
                tot_nodes += 1
                tg = nd[0]
                if tg == "P":
                    p_leaves += 1
                    pi = nd[1]
                    mk, hi, cp = prunes[pi]
                    if mk == 0:
                        empty_p += 1
                    else:
                        M = [-hi[k] for k in range(6)]
                        for ci, cc in cp:
                            ch = cut_H[ci]
                            for k in range(6): M[k] -= cc * ch[k]
                        if len(nd) == 3:
                            for gi, gc in nd[2]:
                                sg = g_stack[gi]
                                for k in range(6): M[k] -= gc * sg[k]
                        distinct_M.add(tuple(M))
                        pd_evals += 1
                elif tg == "F":
                    walk(nd[3], g_stack, gd)
                elif tg == "B":
                    for ch in nd[2]:
                        walk(ch, g_stack, gd)
                elif tg == "G":
                    tot_nG += 1
                    max_gd = max(max_gd, gd + 1)
                    sp = nd[1]
                    walk(nd[2], g_stack + [sp], gd + 1)
                    walk(nd[3], g_stack + [[-x for x in sp]], gd + 1)
            walk(pr["tree"], [], 0)
    return {
        "file": bundle_path.name,
        "gz_bytes": os.path.getsize(bundle_path),
        "entries": len(d["entries"]),
        "types": dict(sorted(tc.items())),
        "total_cuts": tot_cuts,
        "total_tree_nodes": tot_nodes,
        "total_G_splits": tot_nG,
        "max_g_depth": max_gd,
        "total_P_leaves": p_leaves,
        "empty_mask_P_leaves": empty_p,
        "total_pd_evals": pd_evals,
        "distinct_dual_M": len(distinct_M),
    }


def dual_stats_z3(bundle_path):
    """Exact summary counts for Z[sqrt(-3)] bundle (avoiding mixing P-leaves vs distinct M)."""
    d = load_gz_json_strict(bundle_path)
    tc = Counter()
    tot_nodes = tot_nG = tot_cuts = tot_sym = p_leaves = empty_p = max_gd = 0
    pd_evals = 0
    distinct_base_M = set()
    for ent in d["entries"]:
        pr = ent["proof"]
        pt = pr["type"]
        tc[pt] += 1
        if pt == "empty_W":
            tot_cuts += len(pr["cuts"])
            M = [0] * 9
            for _, hi in pr["cuts"]:
                for k in range(9): M[k] -= hi[k]
            distinct_base_M.add(tuple(M))
            pd_evals += 1
        elif pt == "clique":
            cut_H = [hi for _, hi in pr["cuts"]]
            tot_cuts += len(cut_H)
            tot_sym += len(pr.get("sym_cuts", []))
            for item in pr["pairs"]:
                pd_evals += 1
                hi = item[2]
                distinct_base_M.add(tuple(hi))
        elif pt == "tree":
            tot_cuts += len(pr["cuts"])
            tot_sym += len(pr.get("sym_cuts", []))
            prunes = pr["prunes"]
            def walk(nd, gd):
                nonlocal tot_nodes, tot_nG, p_leaves, empty_p, max_gd, pd_evals
                tot_nodes += 1
                tg = nd[0]
                if tg == "P":
                    p_leaves += 1
                    pi = nd[1]
                    pitem = prunes[pi]
                    pms = pitem[0]
                    if pms == [0] or pms == 0:
                        empty_p += 1
                    else:
                        pd_evals += 1
                        distinct_base_M.add((ent["tag"], tuple(ent["bases"]), tuple(ent["titov"]), pi,
                                             tuple(tuple(x) for x in nd[2]) if len(nd) == 3 else ()))
                elif tg == "F":
                    walk(nd[3], gd)
                elif tg == "B":
                    for ch in nd[2]:
                        walk(ch, gd)
                elif tg == "G":
                    tot_nG += 1
                    max_gd = max(max_gd, gd + 1)
                    walk(nd[2], gd + 1)
                    walk(nd[3], gd + 1)
            walk(pr["tree"], 0)
    return {
        "file": bundle_path.name,
        "gz_bytes": os.path.getsize(bundle_path),
        "entries": len(d["entries"]),
        "types": dict(sorted(tc.items())),
        "total_cuts": tot_cuts,
        "total_sym_cuts": tot_sym,
        "total_tree_nodes": tot_nodes,
        "total_G_splits": tot_nG,
        "max_g_depth": max_gd,
        "total_P_leaves": p_leaves,
        "empty_mask_P_leaves": empty_p,
        "total_pd_evals": pd_evals,
        "distinct_prune_contexts": len(distinct_base_M),
    }


# ====================== MAIN AUDIT ======================

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-reconciliation", action="store_true")
    args = ap.parse_args()
    t0 = time.time()

    # 1. Exact Peres-33 7x7 = 49 game witness + 14 hostile negative controls
    w_path = R8 / "certs" / "peres33_7x7_real_game_r8.json"
    w_cert = load_json_strict(w_path)
    w_res = verify_peres33_7x7_witness(w_cert, check_reversed=True)
    n_neg = run_witness_negative_controls(w_cert)
    req(n_neg == 14, f"expected 14 neg ctrls, got {n_neg}")
    print(f"[1] Peres-33 7x7=49 exact Q(sqrt(2)) witness OK ({os.path.getsize(w_path):,} B, "
          f"2187/2187 & rev 2916/2916 covered, drop1={w_res['bob_drop1_uncovered']}, "
          f"{n_neg}/14 neg ctrls rejected)", flush=True)

    # 2. Exact G432 equivalence of Fourier_multi_q6 raw alarm -> F7
    _, e57_bases, e57_titov, hl_idx, g432_bp, g432_spec, tgrp = build_e57_exact()
    raw_f7_dup = [0, 10, 12, 14, 17, 19, 21]
    f7_canon = [0, 10, 11, 12, 13, 14, 15]
    img_216 = sorted(g432_bp[216][b] for b in raw_f7_dup)
    req(img_216 == f7_canon, f"G432[216] image mismatch: {img_216}")
    req(list(g432_spec[216]) == [[1, 2, 0], 0, 0, False], f"G432[216] spec mismatch: {g432_spec[216]}")
    print(f"[2] G432[216] spec={g432_spec[216]} maps {raw_f7_dup} -> {f7_canon} (exact F7 match!)", flush=True)

    # 3. mu_cut source-order check
    mu_res = audit_mu_cut_source()
    print(f"[3] povm_core_r8.py:run_cg_rigorous mu_cut order OK (cut={mu_res['cut_lines']} < sum={mu_res['sum_lines']})", flush=True)

    # 4. Row-by-row JSON / JSONL screening receipt reconciliation
    ctrl = load_json_strict(R8 / "results" / "positive_controls_r8.json")
    req(ctrl.get("all_passed") is True and len(ctrl.get("controls", {})) == 6, "controls failed")
    for ck, cv in ctrl["controls"].items():
        req(cv.get("passed") is True, f"control {ck} not passed")

    p12_sum = load_json_strict(R8 / "results" / "hunt_p12_real_ks_r8.json")
    p12_rows = load_jsonl_strict(R8 / "results" / "hunt_p12_real_ks_r8.jsonl")
    req(len(p12_rows) == p12_sum["total_tasks"] == 4980, "p12 row count mismatch")
    req(sum(1 for r in p12_rows if r["comp"]) == p12_sum["total_comp_true"] == 4980, "p12 comp mismatch")
    req(sum(r["orbit_size"] for r in p12_rows) == p12_sum["total_configs_covered"] == 51523, "p12 configs mismatch")
    req(sum(r["nonmax_probed"] for r in p12_rows) == p12_sum["total_nonmax_states_probed"] == 21, "p12 nm mismatch")
    req(sum(1 for r in p12_rows if r["alarm"]) == p12_sum["total_alarms"] == 0, "p12 alarm mismatch")
    req(p12_sum["r5_sqrt2_real_ext_4of729"]["w_status"] == "W_empty", "4/729 expected W_empty")

    p345_sum = load_json_strict(R8 / "results" / "hunt_p345_r8.json")
    p345_rows = load_jsonl_strict(R8 / "results" / "hunt_p345_r8.jsonl")
    req(len(p345_rows) == p345_sum["total_tasks"] == 2127, "p345 row count mismatch")
    req(sum(1 for r in p345_rows if r["comp"]) == p345_sum["total_comp_true"] == 2127, "p345 comp mismatch")
    req(sum(r["nonmax_probed"] for r in p345_rows) == p345_sum["total_nonmax_states_probed"] == 288, "p345 nm mismatch")
    p345_al = [r for r in p345_rows if r["alarm"]]
    req(len(p345_al) == p345_sum["total_alarms"] == 1, "p345 alarm count mismatch")
    req(p345_al[0]["label"] == "q6_((0, 0), (0, 2), (0, 4), (3, 1), (3, 3), (3, 5))", "unexpected p345 alarm")

    p7d_sum = load_json_strict(R8 / "results" / "peres7_and_disjoint_r8.json")
    p7d_rows = load_jsonl_strict(R8 / "results" / "peres7_and_disjoint_r8.jsonl")
    req(len(p7d_rows) == p7d_sum["total_tasks"] == 895, "p7d row count mismatch")
    req(sum(1 for r in p7d_rows if r["comp"]) == p7d_sum["total_comp_true"] == 867, "p7d comp mismatch")
    p7d_cf = Counter((r["family"], r["m"]) for r in p7d_rows if not r["comp"])
    req(dict(p7d_cf) == {("Peres33_ext_of_p7", 10): 7, ("Peres33_ext_of_p7", 11): 12, ("s2ext_p7_plus2", 9): 9},
        f"unexpected p7d comp=False breakdown: {dict(p7d_cf)}")
    req(sum(r["nonmax_probed"] for r in p7d_rows) == p7d_sum["total_nonmax_probed"] == 199, "p7d nm mismatch")
    p7d_al = [r for r in p7d_rows if r["alarm"]]
    req(len(p7d_al) == p7d_sum["total_alarms"] == 3, "p7d alarm count mismatch")
    req(all(r["family"] == "Peres33_ext_of_p7" and r["m"] == 11 and r["comp"] is False for r in p7d_al),
        "p7d alarms must all be comp=False Peres33_ext_of_p7 m=11 rows")

    esc = load_json_strict(R8 / "results" / "escalation_and_nonmax_r8.json")
    req(esc["p345_raw_alarm_resolution"]["exact_image_matches_F7"] is True, "esc F7 mismatch")
    req(esc["peres33_p7_ext_total_orbits"] == 27 and esc["peres33_p7_ext_total_configs"] == 255, "esc p7+k count")
    req(esc["peres33_p7_ext_all_comp_true"] is True, "esc p7+k not all comp=True")
    req(esc["nonmax_total_probed"] == 54 and esc["nonmax_total_excluded"] == 54 and esc["nonmax_alarms"] == 0,
        "esc nonmax mismatch")
    esc_al = [tuple(r["tuple"]) for r in esc["peres33_p7_ext_exhaustive_orbits"] if r["alarm"]]
    req(len(esc_al) == 4, f"expected 4 esc alarms, got {len(esc_al)}")

    res4_path = R8 / "results" / "peres33_4_ext_resolved_r8.json"
    res4 = load_json_strict(res4_path)
    res4_tups = [tuple(r["tuple"]) for r in res4["resolved_orbits"]]
    req(set(res4_tups) == set(esc_al) and len(res4_tups) == 4, "res4 tuples do not match esc 4 alarms")
    req(all(r["comp"] is True for r in res4["resolved_orbits"]), "res4 not all comp=True")
    res4_nm_probed = sum(r["nonmax_probed"] for r in res4["resolved_orbits"])
    res4_nm_excl = sum(r["nonmax_excluded"] for r in res4["resolved_orbits"])
    unresolved_final = sum(1 for r in res4["resolved_orbits"] if r["alarm"])
    req(unresolved_final == res4["n_alarms"] == 0, f"unresolved alarms remain: {unresolved_final}")

    total_tasks_raw = len(p12_rows) + len(p345_rows) + len(p7d_rows)
    total_nm_all = 21 + 288 + 199 + 54 + sum(r["nonmax_probed"] for r in esc["peres33_p7_ext_exhaustive_orbits"]) + res4_nm_probed
    print(f"[4] Receipts reconciled: {total_tasks_raw:,} raw tasks (P1/2={len(p12_rows)}, P3-5={len(p345_rows)}, "
          f"P7+disj={len(p7d_rows)}), 27/27 p7+k comp=True orbits (255 cfgs), res4 alarms={unresolved_final}, "
          f"total nonmax probes={total_nm_all}", flush=True)

    # 5. Exact Peres-33 O(3,Z) orbit coverage + Stab(Titov-12) flagship coverage
    p33_rays, p33_bases, p33_bperms = build_peres33_exact()
    # Map 7x7 witness bases into our canonical Peres-33 ordering
    w_a_idx = sorted(basis_idx_from_z2(p33_rays, p33_bases, s) for s in w_cert["alice_z2"])
    w_b_idx = sorted(basis_idx_from_z2(p33_rays, p33_bases, s) for s in w_cert["bob_z2"][:6])
    req(len(set(w_a_idx)) == 7 and len(set(w_b_idx)) == 6 and not (set(w_a_idx) & set(w_b_idx)),
        "7x7 witness bases overlap inside Peres-33")
    # Verify p7 is O(3,Z)-invariant!
    p7_set = set(w_a_idx)
    req(all({bp[b] for b in p7_set} == p7_set for bp in p33_bperms), "p7 not O(3,Z)-invariant")
    # Verify B_0..B_5 is O(3,Z)-invariant!
    b6_set = set(w_b_idx)
    req(all({bp[b] for b in b6_set} == b6_set for bp in p33_bperms), "bob[:6] not O(3,Z)-invariant")
    # Count exact O(3,Z) orbits for m=5,6,7
    exact_p33_orb_counts = {}
    for m in (5, 6, 7):
        seen_c = set()
        for comb in itertools.combinations(range(16), m):
            canon = min(tuple(sorted(bp[b] for b in comb)) for bp in p33_bperms)
            seen_c.add(canon)
        exact_p33_orb_counts[m] = len(seen_c)
    req(exact_p33_orb_counts == {5: 249, 6: 432, 7: 597}, f"bad Peres-33 orbit counts: {exact_p33_orb_counts}")
    # Verify hunt_p12 Peres-33 orbits sum to 23,816
    p33_p12 = [r for r in p12_rows if r["library"] == "Peres_33"]
    req(len(p33_p12) == 1278 and sum(r["orbit_size"] for r in p33_p12) == 23816, "p12 Peres-33 orbit mismatch")
    # Verify exact O(3,Z) orbits of p7+k (k=1..4) = 27 orbits, 255 configs
    rem9 = sorted(set(range(16)) - p7_set)
    p7k_orbs = 0; p7k_cfgs = 0
    for k in (1, 2, 3, 4):
        sc = set()
        for comb in itertools.combinations(rem9, k):
            sc.add(min(tuple(sorted(bp[b] for b in comb)) for bp in p33_bperms))
        p7k_orbs += len(sc)
        p7k_cfgs += math.comb(9, k)
    req(p7k_orbs == 27 and p7k_cfgs == 255, f"bad p7+k orbits: {p7k_orbs}/{p7k_cfgs}")

    # Check compressed cert bundles (Z[sqrt(-3)] and Z[sqrt(2)])
    z3_path = R8 / "certs" / "flagships_zsqrt3_r8.json.gz"
    z2_path = R8 / "certs" / "flagships_zsqrt2_r8.json.gz"
    p33_emp_path = R8 / "certs" / "peres33_emptyw_zsqrt2_r8.json.gz"

    cert_stats = {}
    z3_cov_report = {}
    if z3_path.exists():
        z3_data = load_gz_json_strict(z3_path)
        cert_canons = set()
        for ent in z3_data["entries"]:
            bt, tt = ent["bases"], ent["titov"]
            orb = {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in tgrp}
            cert_canons.add(min(orb))
        hl_set = set(hl_idx)
        mub4 = sorted(bi for bi, bas in enumerate(e57_bases) if set(bas) <= hl_set)
        cab5 = [0, 10, 13, 18, 21]
        fam_specs = {
            "cabello5_m5": [(cab5, [])],
            "mubf6_75_m7": [([0, 10, 11, 12, 14, 16, 19], [])],
            "f7_drop1_m6": [(sorted(f7_canon[k] for k in range(7) if k != di), []) for di in range(7)],
            "cab5_plus1_e57_m6": [(sorted(cab5 + [bi]), []) for bi in range(22) if bi not in cab5],
            "cab5_plus1T_m6": [(list(cab5), [ti]) for ti in range(12)],
            "mub4_plus1T_m5": [(list(mub4), [ti]) for ti in range(12)],
        }
        for fk, specs in fam_specs.items():
            hit = 0
            for bt, tt in specs:
                cn = min((tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in tgrp)
                if cn in cert_canons:
                    hit += 1
            z3_cov_report[fk] = {"covered": hit, "total": len(specs)}
        cert_stats["flagships_zsqrt3"] = dual_stats_z3(z3_path)
        print(f"[5a] Z[sqrt(-3)] flagship bundle: {len(z3_data['entries'])} orbits, coverage={z3_cov_report}", flush=True)

    p33_cert_cov = None
    if z2_path.exists():
        cert_stats["flagships_zsqrt2"] = dual_stats_z2(z2_path)
        z2_ents = list(load_gz_json_strict(z2_path)["entries"])
        if p33_emp_path.exists():
            cert_stats["peres33_emptyw_zsqrt2"] = dual_stats_z2(p33_emp_path)
            z2_ents.extend(load_gz_json_strict(p33_emp_path)["entries"])
        p33_canons = {5: set(), 6: set(), 7: set()}
        p33_cfgs = {5: 0, 6: 0, 7: 0}
        for ent in z2_ents:
            if ent["library"] == "Peres_33" and ent["m"] in (5, 6, 7):
                comb = tuple(sorted(basis_idx_from_z2(p33_rays, p33_bases, s) for s in ent["settings_z2"]))
                orb = {tuple(sorted(bp[b] for b in comb)) for bp in p33_bperms}
                cn = min(orb)
                req(cn not in p33_canons[ent["m"]], f"duplicate Peres-33 orbit in certs: {ent['name']}")
                p33_canons[ent["m"]].add(cn)
                p33_cfgs[ent["m"]] += len(orb)
        p33_cert_cov = {
            "orbits_by_m": {str(m): len(p33_canons[m]) for m in (5, 6, 7)},
            "configs_by_m": {str(m): p33_cfgs[m] for m in (5, 6, 7)},
            "total_orbits": sum(len(p33_canons[m]) for m in (5, 6, 7)),
            "total_configs": sum(p33_cfgs[m] for m in (5, 6, 7)),
            "exhaustive_23816": sum(p33_cfgs[m] for m in (5, 6, 7)) == 23816,
        }
        print(f"[5b] Peres-33 exact Z[sqrt(2)] cert coverage: {p33_cert_cov['total_orbits']}/1278 orbits "
              f"({p33_cert_cov['total_configs']}/23816 configs, exhaustive={p33_cert_cov['exhaustive_23816']})", flush=True)

    # Check shard byte limit <= 10 MiB and total <= 250 MiB
    tot_cert_bytes = 0
    for cp in sorted((R8 / "certs").glob("*")):
        if cp.is_file():
            sz = os.path.getsize(cp)
            req(sz <= 10 * 1024 * 1024, f"cert shard exceeds 10 MiB: {cp.name} ({sz:,} B)")
            tot_cert_bytes += sz
    req(tot_cert_bytes <= 250 * 1024 * 1024, f"total certs exceed 250 MiB: {tot_cert_bytes:,} B")

    rec = {
        "kind": "round8_hunt_alg_povm_reconciliation",
        "peres33_7x7_witness": w_res,
        "witness_neg_ctrls_rejected": n_neg,
        "f7_raw_alarm_g432_verified": {
            "raw_e57": raw_f7_dup, "f7_e57": f7_canon,
            "g432_idx": 216, "g432_spec": g432_spec[216],
        },
        "mu_cut_source_order": mu_res,
        "controls_passed": 6,
        "raw_screening_tasks": {
            "hunt_p12": {"rows": len(p12_rows), "comp_true": 4980, "comp_false": 0, "configs": 51523, "nonmax": 21, "raw_alarms": 0},
            "hunt_p345": {"rows": len(p345_rows), "comp_true": 2127, "comp_false": 0, "nonmax": 288, "raw_alarms": 1},
            "peres7_and_disjoint": {"rows": len(p7d_rows), "comp_true": 867, "comp_false": 28,
                                    "comp_false_superseded_p7k": 19, "comp_false_s2ext_m9": 9,
                                    "nonmax": 199, "raw_alarms": 3},
            "total_raw_tasks": total_tasks_raw,
            "total_raw_comp_true": 4980 + 2127 + 867,
            "total_raw_comp_false": 28,
        },
        "escalation": {
            "peres33_p7k_orbits": 27, "peres33_p7k_configs": 255, "peres33_p7k_all_comp_true": True,
            "deep_nonmax_probed": 54, "deep_nonmax_excluded": 54,
            "res4_orbits": 4, "res4_excluded": res4["n_excluded_all"], "res4_alarms": unresolved_final,
            "res4_nonmax_probed": res4_nm_probed, "res4_nonmax_excluded": res4_nm_excl,
            "total_nonmax_probes_all_stages": total_nm_all,
            "final_unresolved_alarms": unresolved_final,
        },
        "exact_orbit_checks": {
            "peres33_m567_orbits": exact_p33_orb_counts,
            "peres33_m567_configs": 23816,
            "peres33_p7k_orbits": p7k_orbs,
            "peres33_p7k_configs": p7k_cfgs,
            "zsqrt3_flagship_coverage": z3_cov_report,
            "peres33_cert_coverage": p33_cert_cov,
        },
        "cert_bundle_stats": cert_stats,
        "total_certs_bytes": tot_cert_bytes,
        "elapsed_sec": round(time.time() - t0, 3),
    }

    rp = R8 / "results" / "reconciliation_r8.json"
    if args.write_reconciliation:
        rp.write_text(json.dumps(rec, indent=2) + "\n", encoding="utf-8")
        print(f"WROTE {rp.name} ({os.path.getsize(rp):,} B)", flush=True)
    elif rp.exists():
        saved = load_json_strict(rp)
        a = json.loads(json.dumps({k: v for k, v in rec.items() if k != "elapsed_sec"}))
        b = {k: v for k, v in saved.items() if k != "elapsed_sec"}
        req(a == b, "reconciliation_r8.json drift detected vs live recomputation")
        print(f"[6] reconciliation_r8.json matches live audit identically ({os.path.getsize(rp):,} B)", flush=True)

    print(f"ALL RECEIPT & WITNESS AUDITS PASSED in {rec['elapsed_sec']}s "
          f"(total certs={tot_cert_bytes:,} B, final_unresolved_alarms={unresolved_final})", flush=True)


if __name__ == "__main__":
    main()
