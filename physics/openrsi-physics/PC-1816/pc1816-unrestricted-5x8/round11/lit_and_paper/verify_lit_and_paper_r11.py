#!/usr/bin/env python3
"""
Round 11 -- Line 6 (`round11/lit_and_paper/`): Standalone Zero-Float Exact Verifier.

Stock Python 3.9+ stdlib ONLY (zero third-party or repo imports, zero float literals,
zero float()/complex() calls). Refuses -O / -OO / PYTHONOPTIMIZE and unknown CLI flags.

Verifies:
  [1/6] Live cryptographic check of ALL 38 frozen prior SHA256SUMS manifests (884/884
        files across followup/ and round3/-round10/) + frozen RESULTS.md (80,910 B,
        preserved [:69770] & [:60774]) and HANDOFF.md (27,349 B).
  [2/6] Strict zero-float verification of `certs/theorem_registry_r11.json`:
        35 exact theorems across Rounds 1-10, exact `claim_label == "exact"`, every
        pinned certificate/verifier verified live against disk AND frozen SHA256SUMS,
        plus exact Fraction cross-theorem bound orderings.
  [3/6] Bijective theorem-ID binding between `CONSOLIDATED_THEOREMS.md` and
        `certs/theorem_registry_r11.json` (35/35 matched, 0 missing, 0 orphans).
  [4/6] Strict zero-float verification of `results/literature_refresh_r11.json` (16
        refs, strict `claim_label == "literature"`, honest caveats) and bijective
        LIT-01..LIT-16 binding with `LITERATURE_REFRESH.md`.
  [5/6] 34 non-vacuous built-in hostile negative controls (explicit positive baselines
        + exact `must_contain` rejection assertions, zero `and False` placeholders).
  [6/6] Optional `--write-summary` emitting zero-drift `results/lit_and_paper_summary_r11.json`.
"""
import copy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import time

# ==================== HARDENED STARTUP GUARDS ====================
if sys.flags.optimize != 0:
    sys.stderr.write("FATAL: verifier refuses Python optimization (-O / -OO).\n")
    sys.exit(2)
if os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("FATAL: verifier refuses PYTHONOPTIMIZE environment setting.\n")
    sys.exit(2)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


# ==================== STRICT ZERO-FLOAT JSON PARSING ====================

def is_strict_int(x):
    return type(x) is int


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_float(s):
    raise ValueError(f"Float/scientific literal forbidden: {s!r}")


def _reject_const(s):
    raise ValueError(f"Non-standard JSON constant forbidden: {s!r}")


def load_exact_json_str(text):
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_reject_float,
        parse_constant=_reject_const,
    )


def load_exact_json(path):
    return load_exact_json_str(Path(path).read_text(encoding="utf-8"))


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def parse_rat_pair(val, label):
    if not (isinstance(val, list) and len(val) == 2 and is_strict_int(val[0]) and is_strict_int(val[1])):
        raise ValueError(f"Invalid rational pair for {label}: {val!r}")
    if val[1] <= 0:
        raise ValueError(f"Non-positive rational denominator for {label}: {val[1]}")
    return Fraction(val[0], val[1])


# ==================== [1/6] FROZEN MANIFESTS & TOP-LEVEL PINS ====================

FROZEN_ROOTS = ("followup", "round3", "round4", "round5", "round6", "round7", "round8", "round9", "round10")


def verify_frozen_manifests_live():
    manifests = sorted(
        m for r in FROZEN_ROOTS for m in (ROOT / r).rglob("SHA256SUMS")
    )
    if len(manifests) != 38:
        raise ValueError(f"Expected 38 frozen prior SHA256SUMS manifests, found {len(manifests)}")

    live_index = {}  # rel_path -> (sha256, bytes, manifest_rel)
    manifest_counts = {}
    for m in manifests:
        mrel = str(m.relative_to(ROOT))
        mdir = m.parent
        cnt = 0
        for ln in m.read_text(encoding="utf-8").splitlines():
            s = ln.strip()
            if not s:
                continue
            h, fn = s.split(None, 1)
            fn = fn.lstrip("*")
            p = mdir / fn
            if not p.is_file():
                raise ValueError(f"Missing frozen file {p} listed in {mrel}")
            rel = os.path.normpath(os.path.join(str(mdir.relative_to(ROOT)), fn))
            if rel.startswith(".."):
                raise ValueError(f"Manifest entry escapes repo root: {rel}")
            actual = sha256_file(p)
            if actual != h:
                raise ValueError(f"Frozen SHA-256 mismatch for {rel}: got {actual}, expected {h}")
            live_index[rel] = (h, p.stat().st_size, mrel)
            cnt += 1
        manifest_counts[mrel] = cnt

    total_entries = sum(manifest_counts.values())
    if total_entries != 884:
        raise ValueError(f"Expected 884 frozen prior SHA-256 entries, got {total_entries}")
    return live_index, manifest_counts


def verify_top_pins(top_pins):
    req = {"RESULTS.md", "HANDOFF.md"}
    if not isinstance(top_pins, dict) or set(top_pins.keys()) != req:
        raise ValueError("frozen_top_pins keys mismatch")

    res_p = ROOT / "RESULTS.md"
    res_bytes = res_p.read_bytes()
    rp = top_pins["RESULTS.md"]
    if not is_strict_int(rp.get("bytes")) or rp["bytes"] != 80910 or len(res_bytes) < 80910:
        raise ValueError(f"RESULTS.md byte count mismatch: {rp.get('bytes')} vs {len(res_bytes)}")
    if hashlib.sha256(res_bytes[:80910]).hexdigest() != rp.get("sha256"):
        raise ValueError("RESULTS.md SHA-256 mismatch")
    if hashlib.sha256(res_bytes[:69770]).hexdigest() != rp.get("prefix_69770_sha256"):
        raise ValueError("RESULTS.md[:69770] prefix SHA-256 mismatch")
    if hashlib.sha256(res_bytes[:60774]).hexdigest() != rp.get("prefix_60774_sha256"):
        raise ValueError("RESULTS.md[:60774] prefix SHA-256 mismatch")

    ho_p = ROOT / "HANDOFF.md"
    ho_bytes = ho_p.read_bytes()
    hp = top_pins["HANDOFF.md"]
    if not is_strict_int(hp.get("bytes")) or hp["bytes"] != len(ho_bytes) or len(ho_bytes) != 27349:
        raise ValueError(f"HANDOFF.md byte count mismatch: {hp.get('bytes')} vs {len(ho_bytes)}")
    if hashlib.sha256(ho_bytes).hexdigest() != hp.get("sha256"):
        raise ValueError("HANDOFF.md SHA-256 mismatch")


# ==================== [2/6] EXACT THEOREM REGISTRY VERIFICATION ====================

def verify_cross_theorem_bounds(bounds_by_id):
    """Verify exact rational inequalities & progressions across Rounds 1-10 in pure Fraction."""
    u1 = bounds_by_id["THM-U01"]
    u3 = bounds_by_id["THM-U03"]
    u4 = bounds_by_id["THM-U04"]
    u5 = bounds_by_id["THM-U05"]
    u6 = bounds_by_id["THM-U06"]
    u7 = bounds_by_id["THM-U07"]
    u8 = bounds_by_id["THM-U08"]
    g1 = bounds_by_id["THM-G01"]
    g3 = bounds_by_id["THM-G03"]
    r1 = bounds_by_id["THM-R01"]
    r2 = bounds_by_id["THM-R02"]
    r3 = bounds_by_id["THM-R03"]
    f3 = bounds_by_id["THM-F03"]
    n1 = bounds_by_id["THM-N01"]
    p2 = bounds_by_id["THM-P02"]
    p4 = bounds_by_id["THM-P04"]

    # 1) 4xB Tr(G^2) strict tightening chain: W6c < W6b < W6a < A5 < A1 < C2∩T5(4) < C2 < Heron 1/2 < m5 9/16 < m6 16/25
    tr_chain = [
        ("W6c", u6["w6c_trG2_strict_ub"]),
        ("W6b", u6["w6b_trG2_strict_ub"]),
        ("W6a", u6["w6a_trG2_strict_ub"]),
        ("A5", u5["a5_trG2_strict_ub"]),
        ("A1", u5["a1_allcd_trG2_strict_ub"]),
        ("C2_cap_T5", u1["c2_cap_t5_k4_trG2_strict_ub"]),
        ("C2", u4["c2_trG2_strict_ub"]),
        ("Heron", u1["heron_trG2_strict_ub"]),
        ("m5_allcd", u7["m5_allcd_trG2_ub"]),
        ("m6_allcd", u7["m6_allcd_trG2_ub"]),
    ]
    for (n_a, va), (n_b, vb) in zip(tr_chain, tr_chain[1:]):
        if not (va < vb):
            raise ValueError(f"Tr(G^2) bound ordering violated: {n_a} ({va}) not < {n_b} ({vb})")

    # 2) 4xB lambda_min tightening chain: U1b < T5(4) 2/199 < C2 < C2∩T5(4) < W6b < W6c < S2 shared-ray ub
    lm_chain = [
        ("U1b", u3["u1b_lmin_lb_approx"]),
        ("T5_k4", u1["inf_g3_k4"]),
        ("C2", u4["c2_lmin_strict_lb"]),
        ("C2_cap_T5", u1["c2_cap_t5_k4_lmin_strict_lb"]),
        ("W6b", u6["w6b_lmin_lb"]),
        ("W6c", u6["w6c_lmin_lb"]),
        ("S2_ub", u3["s2_shared_ray_lmin_ub"]),
    ]
    for (n_a, va), (n_b, vb) in zip(lm_chain, lm_chain[1:]):
        if not (va < vb):
            raise ValueError(f"lambda_min bound ordering violated: {n_a} ({va}) not < {n_b} ({vb})")

    # 3) Universal lambda_max chain: W6c < C2 < Thm U1 (2/3)
    if not (u6["w6c_lmax_ub"] < u4["c2_lmax_strict_ub"] < u8["universal_lmax_ub"] == Fraction(2, 3)):
        raise ValueError("lambda_max bound chain violated")

    # 4) Hesse local rigidity progression: R4 < R5 < R6
    if not (r1["r4_unaligned_proj_radius"] < r2["r5_unaligned_proj_radius"] < r3["r6_unaligned_proj_radius"]):
        raise ValueError("Hesse unaligned projector radius progression violated")
    if not (r2["r5_b3_radius"] < r3["r6_b3_radius"]):
        raise ValueError("Hesse B3 radius progression violated")
    if not (r2["r5_povm_cluster_radius_wmin0"] < r3["r6_povm_cluster_radius_wmin0"]):
        raise ValueError("Hesse POVM cluster radius progression violated")

    # 5) R10 nonmax deviation ordering (exact d_F^2 < Heron 1/6)
    dev_chain = [
        ("rec_m5_SO3_WR", n1["rec_m5_SO3_WR_dF2_exact"]),
        ("rec_m5_SO3", n1["rec_m5_SO3_dF2_exact"]),
        ("E57_m5", n1["e57_m5_dF2_exact"]),
        ("rec_m5_U3", n1["rec_m5_U3_dF2_exact"]),
        ("rec_m5_mix33334", n1["rec_m5_mix33334_dF2_exact"]),
        ("E57_m6", n1["e57_m6_dF2_exact"]),
        ("rec_m6_SO3", n1["rec_m6_SO3_dF2_exact"]),
        ("rec_m6_U3", n1["rec_m6_U3_dF2_exact"]),
        ("Heron_dF2", Fraction(1, 6)),
    ]
    for (n_a, va), (n_b, vb) in zip(dev_chain, dev_chain[1:]):
        if not (va < vb):
            raise ValueError(f"Nonmax d_F^2 ordering violated: {n_a} ({va}) not < {n_b} ({vb})")

    # 6) Projective R_min(7..13) strict monotonicity & core count
    rmin_seq = [p2[f"Rmin_k{k:02d}"] for k in range(7, 14)]
    for a, b in zip(rmin_seq, rmin_seq[1:]):
        if not (a < b):
            raise ValueError(f"R_min sequence not strictly increasing: {rmin_seq}")
    if p4["total_c3_cores_r4_to_r10"] != Fraction(164, 1):
        raise ValueError("Total C^3 cores count mismatch")

    # 7) F(U) exact volume consistency & game product ordering
    if not (f3["fund_domain_vol"] == Fraction(25, 216) and f3["o3_allstate_EA_vol"] < f3["fund_domain_vol"]):
        raise ValueError("F(U) fundamental domain / EA volume mismatch")
    if not (Fraction(922, 1000) < f3["o3_allstate_nonpruned_frac"] < Fraction(923, 1000)):
        raise ValueError("F1b nonpruned allstate fraction outside expected bracket")
    if not (g1["e57_both_sides_min_product"] < g3["peres33_real_product"] < g1["real_5x11_product"]):
        raise ValueError("Game product record ordering violated")


def verify_theorem_registry(reg, live_index, manifest_counts):
    req_top = {
        "kind", "date", "frozen_manifest_count", "frozen_entry_count",
        "frozen_manifests", "frozen_top_pins", "theorem_count", "theorems",
    }
    if not isinstance(reg, dict) or set(reg.keys()) != req_top:
        raise ValueError(f"Registry top-level keys mismatch: {set(reg.keys()) if isinstance(reg, dict) else type(reg)}")
    if reg["kind"] != "round11_pc1816_exact_theorem_registry":
        raise ValueError(f"Unexpected registry kind: {reg['kind']!r}")
    if not is_strict_int(reg["frozen_manifest_count"]) or reg["frozen_manifest_count"] != len(manifest_counts):
        raise ValueError("frozen_manifest_count mismatch")
    if not is_strict_int(reg["frozen_entry_count"]) or reg["frozen_entry_count"] != sum(manifest_counts.values()):
        raise ValueError("frozen_entry_count mismatch")
    if reg["frozen_manifests"] != manifest_counts:
        raise ValueError("frozen_manifests per-manifest counts mismatch")
    verify_top_pins(reg["frozen_top_pins"])

    theorems = reg["theorems"]
    if not isinstance(theorems, list) or not is_strict_int(reg["theorem_count"]) or len(theorems) != reg["theorem_count"]:
        raise ValueError("theorem_count mismatch")
    if len(theorems) != 35:
        raise ValueError(f"Expected 35 exact theorems in registry, got {len(theorems)}")

    req_t = {
        "id", "section", "round", "title", "claim_label", "state_scope",
        "povm_scope", "field", "replay_cmd", "pinned_files", "rational_bounds",
        "statement_summary",
    }
    seen_ids = set()
    bounds_by_id = {}
    total_pinned = 0

    for t in theorems:
        if not isinstance(t, dict) or set(t.keys()) != req_t:
            raise ValueError(f"Malformed theorem entry keys for {t.get('id') if isinstance(t, dict) else type(t)}")
        tid = t["id"]
        if not (isinstance(tid, str) and re.fullmatch(r"THM-[A-Z][0-9]{2}", tid)):
            raise ValueError(f"Invalid theorem id: {tid!r}")
        if tid in seen_ids:
            raise ValueError(f"Duplicate theorem id: {tid}")
        seen_ids.add(tid)
        if t["claim_label"] != "exact":
            raise ValueError(f"Theorem {tid} claim_label drift: expected 'exact', got {t['claim_label']!r}")

        pfiles = t["pinned_files"]
        if not (isinstance(pfiles, list) and len(pfiles) >= 1):
            raise ValueError(f"Theorem {tid} has empty pinned_files")
        for pf in pfiles:
            if not (isinstance(pf, dict) and set(pf.keys()) == {"path", "sha256", "bytes", "manifest"}):
                raise ValueError(f"Malformed pinned_file in {tid}")
            rp = pf["path"]
            if rp not in live_index:
                raise ValueError(f"Pinned file {rp} in {tid} not found in frozen SHA256SUMS")
            live_sha, live_sz, live_man = live_index[rp]
            if pf["sha256"] != live_sha:
                raise ValueError(f"SHA-256 mismatch for {rp} in {tid}")
            if not is_strict_int(pf["bytes"]) or pf["bytes"] != live_sz:
                raise ValueError(f"Byte size mismatch for {rp} in {tid}")
            if pf["manifest"] != live_man:
                raise ValueError(f"Manifest reference mismatch for {rp} in {tid}: {pf['manifest']} != {live_man}")
            total_pinned += 1

        rb = t["rational_bounds"]
        if not (isinstance(rb, dict) and len(rb) >= 1):
            raise ValueError(f"Theorem {tid} missing rational_bounds")
        parsed_rb = {}
        for k, v in rb.items():
            parsed_rb[k] = parse_rat_pair(v, f"{tid}.{k}")
        bounds_by_id[tid] = parsed_rb

    verify_cross_theorem_bounds(bounds_by_id)
    return seen_ids, total_pinned


# ==================== [3/6] MANUSCRIPT BIJECTIVE BINDING ====================

def verify_manuscript_links(manuscript_text, reg_ids):
    found_ids = set(re.findall(r"\bTHM-[A-Z][0-9]{2}\b", manuscript_text))
    missing = sorted(reg_ids - found_ids)
    orphans = sorted(found_ids - reg_ids)
    if missing:
        raise ValueError(f"CONSOLIDATED_THEOREMS.md missing registered theorem IDs: {missing}")
    if orphans:
        raise ValueError(f"CONSOLIDATED_THEOREMS.md contains orphan theorem IDs: {orphans}")
    return len(found_ids)


# ==================== [4/6] LITERATURE REFRESH VERIFICATION ====================

def verify_literature_refresh(lit, lit_md_text):
    req_top = {
        "kind", "date", "prior_audit_date", "prior_audit_source",
        "default_claim_label", "headline_verdict", "entries", "coverage_caveats",
    }
    if not isinstance(lit, dict) or set(lit.keys()) != req_top:
        raise ValueError("Literature refresh top-level keys mismatch")
    if lit["kind"] != "round11_literature_refresh_dec2026" or lit["default_claim_label"] != "literature":
        raise ValueError("Literature refresh header/default label mismatch")

    hv = lit["headline_verdict"]
    if hv.get("new_lt45_two_qutrit_game_found") is not False:
        raise ValueError("Unexpected new_lt45_two_qutrit_game_found != False")
    if hv.get("new_exclusion_of_5x8_6x7_4x10_4x11_found") is not False:
        raise ValueError("Unexpected new_exclusion_of_5x8_6x7_4x10_4x11_found != False")
    if not is_strict_int(hv.get("arxiv_2612_hits_in_index")) or hv["arxiv_2612_hits_in_index"] != 0:
        raise ValueError("Unexpected arxiv_2612_hits_in_index != 0")

    entries = lit["entries"]
    if not (isinstance(entries, list) and len(entries) == 16):
        raise ValueError(f"Expected 16 literature entries, got {len(entries) if isinstance(entries, list) else type(entries)}")
    req_e = {"ref_id", "status", "year", "arxiv_id", "venue", "authors", "title", "claim_label", "summary", "comparison_vs_r1_r10"}
    seen_refs = set()
    for e in entries:
        if not isinstance(e, dict) or set(e.keys()) != req_e:
            raise ValueError(f"Malformed literature entry: {e.get('ref_id') if isinstance(e, dict) else type(e)}")
        rid = e["ref_id"]
        if not (isinstance(rid, str) and re.fullmatch(r"LIT-[0-9]{2}", rid)):
            raise ValueError(f"Invalid literature ref_id: {rid!r}")
        if rid in seen_refs:
            raise ValueError(f"Duplicate literature ref_id: {rid}")
        seen_refs.add(rid)
        if e["claim_label"] != "literature":
            raise ValueError(f"Literature entry {rid} claim_label drift: {e['claim_label']!r}")
        if not (is_strict_int(e["year"]) and 2023 <= e["year"] <= 2026):
            raise ValueError(f"Unexpected literature year in {rid}: {e['year']!r}")

    caveats = lit["coverage_caveats"]
    if not (isinstance(caveats, list) and len(caveats) >= 4 and all(isinstance(c, str) and len(c) > 20 for c in caveats)):
        raise ValueError("Literature coverage_caveats missing or too short")

    md_refs = set(re.findall(r"\bLIT-[0-9]{2}\b", lit_md_text))
    missing = sorted(seen_refs - md_refs)
    orphans = sorted(md_refs - seen_refs)
    if missing:
        raise ValueError(f"LITERATURE_REFRESH.md missing ref IDs: {missing}")
    if orphans:
        raise ValueError(f"LITERATURE_REFRESH.md contains orphan ref IDs: {orphans}")
    return len(seen_refs)


# ==================== [5/6] 34 NON-VACUOUS BUILT-IN HOSTILE NEGATIVE CONTROLS ====================

def run_negative_controls(reg, lit, ms_text, lit_md_text, live_index, manifest_counts):
    # Explicit positive baselines first (prove every target verifier function accepts clean input!)
    base_ids, _ = verify_theorem_registry(reg, live_index, manifest_counts)
    verify_manuscript_links(ms_text, base_ids)
    verify_literature_refresh(lit, lit_md_text)

    passed = []

    def must_reject(label, must_contain, fn):
        try:
            fn()
        except (ValueError, KeyError, TypeError) as exc:
            msg = str(exc)
            if must_contain not in msg:
                raise AssertionError(
                    f"NEGATIVE CONTROL {label} rejected for wrong reason: {msg!r} (expected {must_contain!r})"
                )
            passed.append((label, msg[:60]))
            return
        raise AssertionError(f"NEGATIVE CONTROL FAILED (accepted tampered input!): {label}")

    # A. Strict JSON parsing (6)
    must_reject("json_dup_key", "Duplicate JSON key", lambda: load_exact_json_str('{"a": 1, "a": 2}'))
    must_reject("json_float_val", "Float/scientific literal forbidden", lambda: load_exact_json_str('{"a": 0.5}'))
    must_reject("json_sci_notation", "Float/scientific literal forbidden", lambda: load_exact_json_str('{"a": 1e3}'))
    must_reject("json_nan_const", "Non-standard JSON constant", lambda: load_exact_json_str('{"a": NaN}'))
    must_reject("json_inf_const", "Non-standard JSON constant", lambda: load_exact_json_str('{"a": Infinity}'))
    must_reject("json_bool_as_int", "Invalid rational pair", lambda: parse_rat_pair([True, 2], "bool_test"))

    # B. Registry schema & cryptographic pin integrity (12)
    def mut_reg(fn):
        r = copy.deepcopy(reg)
        fn(r)
        verify_theorem_registry(r, live_index, manifest_counts)

    must_reject("reg_bad_kind", "Unexpected registry kind", lambda: mut_reg(lambda r: r.__setitem__("kind", "bogus")))
    must_reject("reg_count_mismatch", "theorem_count mismatch", lambda: mut_reg(lambda r: r.__setitem__("theorem_count", 34)))
    must_reject("reg_dup_thm_id", "Duplicate theorem id", lambda: mut_reg(lambda r: r["theorems"][1].__setitem__("id", r["theorems"][0]["id"])))
    must_reject("reg_label_drift", "claim_label drift", lambda: mut_reg(lambda r: r["theorems"][0].__setitem__("claim_label", "numerical")))
    must_reject("reg_tampered_sha", "SHA-256 mismatch", lambda: mut_reg(lambda r: r["theorems"][0]["pinned_files"][0].__setitem__("sha256", "0" * 64)))
    must_reject("reg_tampered_bytes", "Byte size mismatch", lambda: mut_reg(lambda r: r["theorems"][0]["pinned_files"][0].__setitem__("bytes", 1)))
    must_reject("reg_missing_file", "not found in frozen SHA256SUMS", lambda: mut_reg(lambda r: r["theorems"][0]["pinned_files"][0].__setitem__("path", "nonexistent/file.json")))
    must_reject("reg_wrong_manifest", "Manifest reference mismatch", lambda: mut_reg(lambda r: r["theorems"][0]["pinned_files"][0].__setitem__("manifest", "followup/SHA256SUMS")))
    must_reject("reg_empty_pinned", "empty pinned_files", lambda: mut_reg(lambda r: r["theorems"][0].__setitem__("pinned_files", [])))
    must_reject("reg_results_sha", "RESULTS.md SHA-256 mismatch", lambda: mut_reg(lambda r: r["frozen_top_pins"]["RESULTS.md"].__setitem__("sha256", "f" * 64)))
    must_reject("reg_handoff_bytes", "HANDOFF.md byte count mismatch", lambda: mut_reg(lambda r: r["frozen_top_pins"]["HANDOFF.md"].__setitem__("bytes", 123)))
    must_reject("reg_manifest_count", "frozen_manifest_count mismatch", lambda: mut_reg(lambda r: r.__setitem__("frozen_manifest_count", 37)))

    # C. Exact rational bound checks (8)
    def idx_of(tid):
        return next(i for i, t in enumerate(reg["theorems"]) if t["id"] == tid)

    must_reject("bound_zero_den", "Non-positive rational denominator", lambda: mut_reg(lambda r: r["theorems"][idx_of("THM-U08")]["rational_bounds"].__setitem__("universal_lmax_ub", [2, 0])))
    must_reject("bound_neg_den", "Non-positive rational denominator", lambda: mut_reg(lambda r: r["theorems"][idx_of("THM-U08")]["rational_bounds"].__setitem__("universal_lmax_ub", [2, -3])))
    must_reject("bound_bad_pair", "Invalid rational pair", lambda: mut_reg(lambda r: r["theorems"][idx_of("THM-U08")]["rational_bounds"].__setitem__("universal_lmax_ub", [2, 3, 4])))
    must_reject("bound_w6c_vs_w6b", "Tr(G^2) bound ordering violated", lambda: mut_reg(lambda r: r["theorems"][idx_of("THM-U06")]["rational_bounds"].__setitem__("w6c_trG2_strict_ub", [49, 100])))
    must_reject("bound_lmin_chain", "lambda_min bound ordering violated", lambda: mut_reg(lambda r: r["theorems"][idx_of("THM-U06")]["rational_bounds"].__setitem__("w6c_lmin_lb", [1, 1000])))
    must_reject("bound_hesse_rad", "Hesse unaligned projector radius", lambda: mut_reg(lambda r: r["theorems"][idx_of("THM-R03")]["rational_bounds"].__setitem__("r6_unaligned_proj_radius", [1, 10000])))
    must_reject("bound_nonmax_ord", "Nonmax d_F^2 ordering violated", lambda: mut_reg(lambda r: r["theorems"][idx_of("THM-N01")]["rational_bounds"].__setitem__("rec_m5_U3_dF2_exact", [1, 1000])))
    must_reject("bound_rmin_mono", "R_min sequence not strictly increasing", lambda: mut_reg(lambda r: r["theorems"][idx_of("THM-P02")]["rational_bounds"].__setitem__("Rmin_k12", [18, 1])))

    # D. Manuscript & literature cross-checks (8)
    must_reject("ms_missing_thm", "missing registered theorem IDs", lambda: verify_manuscript_links(ms_text.replace("THM-N01", "REMOVED"), base_ids))
    must_reject("ms_orphan_thm", "orphan theorem IDs", lambda: verify_manuscript_links(ms_text + "\nTHM-Z99\n", base_ids))

    def mut_lit(fn):
        l_copy = copy.deepcopy(lit)
        fn(l_copy)
        verify_literature_refresh(l_copy, lit_md_text)

    must_reject("lit_label_drift", "claim_label drift", lambda: mut_lit(lambda x: x["entries"][0].__setitem__("claim_label", "exact")))
    must_reject("lit_dup_ref_id", "Duplicate literature ref_id", lambda: mut_lit(lambda x: x["entries"][1].__setitem__("ref_id", x["entries"][0]["ref_id"])))
    must_reject("lit_false_lt45", "new_lt45_two_qutrit_game_found", lambda: mut_lit(lambda x: x["headline_verdict"].__setitem__("new_lt45_two_qutrit_game_found", True)))
    must_reject("lit_empty_caveats", "coverage_caveats missing", lambda: mut_lit(lambda x: x.__setitem__("coverage_caveats", [])))
    must_reject("lit_md_missing", "LITERATURE_REFRESH.md missing ref IDs", lambda: verify_literature_refresh(lit, lit_md_text.replace("LIT-16", "REMOVED")))
    must_reject("lit_md_orphan", "LITERATURE_REFRESH.md contains orphan ref IDs", lambda: verify_literature_refresh(lit, lit_md_text + "\nLIT-99\n"))

    if len(passed) != 34:
        raise AssertionError(f"Expected 34 negative controls, got {len(passed)}")
    return len(passed)


# ==================== MAIN ====================

def main(argv):
    allowed = {"--selftest", "--write-summary"}
    for a in argv:
        if a not in allowed:
            sys.stderr.write(f"ERROR: unknown CLI argument {a!r}\n")
            return 2
    do_selftest = "--selftest" in argv
    do_write = "--write-summary" in argv

    t0 = time.monotonic_ns()
    live_index, manifest_counts = verify_frozen_manifests_live()
    print(f"[1/6] Frozen prior manifests LIVE PASS: {sum(manifest_counts.values())}/884 SHA-256 across {len(manifest_counts)}/38 manifests.", flush=True)

    reg_p = HERE / "certs" / "theorem_registry_r11.json"
    reg = load_exact_json(reg_p)
    reg_ids, total_pinned = verify_theorem_registry(reg, live_index, manifest_counts)
    print(f"[2/6] Theorem registry ({reg_p.name}, {reg_p.stat().st_size} B) EXACT PASS: {len(reg_ids)} theorems, {total_pinned} live-pinned frozen files, all cross-theorem rational bounds verified.", flush=True)

    ms_p = HERE / "CONSOLIDATED_THEOREMS.md"
    ms_text = ms_p.read_text(encoding="utf-8")
    n_ms = verify_manuscript_links(ms_text, reg_ids)
    print(f"[3/6] Manuscript binding ({ms_p.name}, {ms_p.stat().st_size} B) PASS: {n_ms}/{len(reg_ids)} theorem IDs bijectively matched.", flush=True)

    lit_p = HERE / "results" / "literature_refresh_r11.json"
    lit_md_p = HERE / "LITERATURE_REFRESH.md"
    lit = load_exact_json(lit_p)
    lit_md_text = lit_md_p.read_text(encoding="utf-8")
    n_lit = verify_literature_refresh(lit, lit_md_text)
    print(f"[4/6] Literature refresh ({lit_p.name} + {lit_md_p.name}) PASS: {n_lit}/16 refs bijectively matched, 0 label drift, 0 <45 claims.", flush=True)

    n_neg = 0
    if do_selftest:
        n_neg = run_negative_controls(reg, lit, ms_text, lit_md_text, live_index, manifest_counts)
        print(f"[5/6] Built-in hostile negative controls PASS: {n_neg}/{n_neg} rejected (with positive baselines + reason match).", flush=True)
    else:
        print("[5/6] Negative controls skipped (pass --selftest to run 34/34).", flush=True)

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    summary = {
        "kind": "round11_lit_and_paper_verified_summary",
        "verifier": "verify_lit_and_paper_r11.py",
        "frozen_manifests": len(manifest_counts),
        "frozen_entries": sum(manifest_counts.values()),
        "registry_sha256": sha256_file(reg_p),
        "registry_bytes": reg_p.stat().st_size,
        "theorem_count": len(reg_ids),
        "pinned_file_refs": total_pinned,
        "literature_sha256": sha256_file(lit_p),
        "literature_entries": n_lit,
        "negative_controls_passed": n_neg,
        "elapsed_ms": elapsed_ms,
    }
    if do_write:
        out_p = HERE / "results" / "lit_and_paper_summary_r11.json"
        out_p.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"[6/6] Wrote zero-drift summary: {out_p.name} ({out_p.stat().st_size} B) in {elapsed_ms} ms.", flush=True)
    else:
        print(f"[6/6] Verification COMPLETE in {elapsed_ms} ms.", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
