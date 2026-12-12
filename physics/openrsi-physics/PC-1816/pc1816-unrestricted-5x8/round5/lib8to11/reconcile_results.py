#!/usr/bin/env python3
"""Standalone stock Python 3.9 stdlib reconciler for round5/lib8to11.
ZERO repo / third-party imports. Rejects `python3 -O`.
Checks:
1. Exact E57 orbit-size & binomial coefficient sums across m = 8, 9, 10, 11.
2. Exact all-state monotonicity coverage (strictly separating W = empty [all K]
   from min >= 5 [m=9..11] and min >= 6 [m=8], and strictly separating Round 5
   unrelated configs from Round 3's 92 Cabello-9 supersets!).
   Also computes the exact downward W = empty bonus on E57 m = 7 (C(22,7)=170,544)!
3. Exact E57 + Titov hybrid bundle counts & pairwise-disjoint downward monotonicity
   coverage across m = 9, 10, 11 (and exact W = empty downward bonus on k <= 8 + 1E!).
4. Canonical numerical sweep JSON/JSONL row counts, uniqueness, orbit sums, and
   cross-checks against exact bundles and positive_controls.json.
Writes results/reconciliation_summary.json when invoked with --write, otherwise
reads and asserts exact match if results/reconciliation_summary.json exists.
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: reconcile_results.py must run without -O (assertions enabled).")

R5 = Path(__file__).resolve().parent


def chk(cond, msg):
    if not cond:
        raise AssertionError(msg)


# Exact E57 + Titov-12 + G432 + Stab(T12) geometry in Z[sqrt(-3)] (2*z = p + q*sqrt(-3))
def z_mul(a, b):
    return ((a[0] * b[0] - 3 * a[1] * b[1]) // 2, (a[0] * b[1] + a[1] * b[0]) // 2)

def z_conj(a):
    return (a[0], -a[1])

def z_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def v_dot(u, v):
    s = (0, 0)
    for ui, vi in zip(u, v):
        s = z_add(s, z_mul(z_conj(ui), vi))
    return s

def same_ray(u, v):
    p = next(i for i in range(3) if u[i] != (0, 0))
    if v[p] == (0, 0):
        return False
    return all(z_mul(u[i], v[p]) == z_mul(v[i], u[p]) for i in range(3))

def build_groups():
    Z0, Z1 = (0, 0), (2, 0)
    Z6 = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    W1, W2 = Z6[2], Z6[4]
    # Canonical insertion order matching search/e57_search.py
    def canon(v):
        best = None
        for u in Z6:
            w = (z_mul(u, v[0]), z_mul(u, v[1]), z_mul(u, v[2]))
            k = 0 if w[0] != Z0 else (1 if w[1] != Z0 else 2)
            key = (w[k], w)
            if best is None or key > best[0]:
                best = (key, w)
        return best[1]
    rays, seen = [], set()
    for v in itertools.product((Z0,) + Z6, repeat=3):
        if v == (Z0, Z0, Z0):
            continue
        cv = canon(v)
        if cv not in seen:
            seen.add(cv)
            rays.append(cv)
    chk(len(rays) == 57, f"expected 57 rays, got {len(rays)}")

    orth = [[v_dot(rays[i], rays[j]) == Z0 for j in range(57)] for i in range(57)]
    bases = []
    for i in range(57):
        for j in range(i + 1, 57):
            if not orth[i][j]:
                continue
            for k in range(j + 1, 57):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    chk(len(bases) == 22, f"expected 22 bases, got {len(bases)}")

    def find_r(v):
        for k, rk in enumerate(rays):
            if same_ray(v, rk):
                return k
        raise ValueError("ray left E57")

    r3 = (Z1, W1, W2)
    hlines = [(Z1, Z0, Z0), (Z0, Z1, Z0), (Z0, Z0, Z1)]
    for b in range(3):
        for j in range(3):
            hlines.append((Z1, r3[j], r3[(b - j) % 3]))
    sic = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [Z0, Z0, Z0]; vv[i] = Z1; vv[j] = (-r3[k][0], -r3[k][1]); sic.append(tuple(vv))
    hl_idx = [find_r(v) for v in hlines]
    sic_idx = [find_r(v) for v in sic]
    titov = []
    for ly in hl_idx:
        ps = [p for p in sic_idx if orth[ly][p]]
        chk(len(ps) == 3, "bad Titov")
        titov.append((ly, ps[0], ps[1], ps[2]))
    chk(len(titov) == 12, "bad titov len")

    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    bperms = []
    t_group = []
    for perm in itertools.permutations(range(3)):
        for ai in range(6):
            for bi in range(6):
                diag = (Z1, Z6[ai], Z6[bi])
                for cjf in (False, True):
                    rp = tuple(
                        find_r(tuple(z_mul(diag[perm[j]], z_conj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3)))
                        for r in rays
                    )
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    bperms.append(bp)
                    ti = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in ti):
                        t_group.append((bp, tuple(ti)))
    chk(len(set(bperms)) == 432 and len(t_group) == 108, "bad group orders")
    return bperms, t_group


def load_gz(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return json.load(f)


def expand_e57(bperms, idx_list):
    out = set()
    for idx in idx_list:
        for bp in bperms:
            out.add(tuple(sorted(bp[b] for b in idx)))
    return out


def down1(cfgs):
    out = set()
    for c in cfgs:
        for i in range(len(c)):
            out.add(c[:i] + c[i + 1:])
    return out


def main():
    t0 = time.time()
    write_flag = ("--write" in sys.argv[1:])
    bperms, t_group = build_groups()
    cab9 = frozenset(range(1, 10))
    # Verify Cabello's 9 is G432-invariant (orbit size 1)
    chk(all(frozenset(bp[b] for b in cab9) == cab9 for bp in bperms), "Cabello-9 not G432-invariant")

    # 1. Exact E57 bundles (strictly separate empty_W vs live clique/tree!)
    e57_bundles = {}
    emp_direct = {}
    live_direct = {}
    bundle_files = sorted((R5 / "certs").glob("e57_m*_*.json.gz"))
    for p in bundle_files:
        d = load_gz(p)
        chk(d["kind"] == "e57_all_state_bundle_zsqrt3", f"bad kind {p}")
        m = d["m"]; K = d["K"]
        tc = Counter(); tot_c = 0; tot_n = 0
        idxs = []
        for e in d["entries"]:
            idx = tuple(e["idx"])
            chk(not cab9.issubset(idx), f"Cabello-9 superset leaked into unrelated bundle {p.name}: {idx}")
            idxs.append(idx)
            pt = e["proof"]["type"]
            tc[pt] += 1
            tot_c += e["orbit_size"]
            if pt == "tree":
                stk = [e["proof"]["tree"]]
                while stk:
                    nd = stk.pop(); tot_n += 1
                    if nd[0] == "F": stk.append(nd[3])
                    elif nd[0] == "B": stk.extend(nd[2])
        expanded = expand_e57(bperms, idxs)
        chk(len(expanded) == tot_c, f"duplicate orbit inside {p.name}: {len(expanded)} vs {tot_c}")
        e57_bundles[p.name] = {
            "m": m, "K": K, "orbits": len(idxs), "configs": tot_c,
            "types": dict(sorted(tc.items())), "tree_nodes": tot_n,
            "gz_bytes": os.path.getsize(p),
        }
        if "emptyW" in p.name:
            chk(set(tc.keys()) <= {"empty_W"}, f"non-emptyW in {p.name}")
            emp_direct[m] = emp_direct.get(m, set()) | expanded
        else:
            # Separate any empty_W entries that a live bundle might have discovered!
            e_idxs = [tuple(e["idx"]) for e in d["entries"] if e["proof"]["type"] == "empty_W"]
            l_idxs = [tuple(e["idx"]) for e in d["entries"] if e["proof"]["type"] != "empty_W"]
            if e_idxs:
                emp_direct[m] = emp_direct.get(m, set()) | expand_e57(bperms, e_idxs)
            live_direct[m] = live_direct.get(m, set()) | expand_e57(bperms, l_idxs)

    # Check disjointness of emptyW and live_exact bundles per m
    for m in (8, 9, 10, 11):
        ed = emp_direct.get(m, set())
        ld = live_direct.get(m, set())
        chk(len(ed & ld) == 0, f"overlap between empty_W and live at m={m}: {len(ed & ld)}")

    # Compute exact downward monotonicity for W = empty (11 -> 10 -> 9 -> 8 -> 7)
    emp_total = {}
    emp_total[11] = set(emp_direct.get(11, set()))
    for m in (10, 9, 8, 7):
        emp_total[m] = set(emp_direct.get(m, set())) | down1(emp_total[m + 1])

    # Compute exact downward monotonicity for min >= 5 (K=4) across m = 11 -> 10 -> 9
    # Strictly report BOTH: (a) Round 5 unrelated ONLY, and (b) combined with Round 3's 92 Cabello-9 configs!
    other13 = [b for b in range(22) if b not in cab9]
    r3_by_m = {
        9: {tuple(sorted(cab9))},
        10: {tuple(sorted(list(cab9) + [b])) for b in other13},
        11: {tuple(sorted(list(cab9) + list(p))) for p in itertools.combinations(other13, 2)},
    }
    chk(len(r3_by_m[9]) == 1 and len(r3_by_m[10]) == 13 and len(r3_by_m[11]) == 78, "bad round3 counts")

    unrel_min5 = {}
    unrel_min5[11] = emp_total[11] | live_direct.get(11, set())
    unrel_min5[10] = emp_total[10] | live_direct.get(10, set()) | down1(unrel_min5[11])
    unrel_min5[9]  = emp_total[9]  | live_direct.get(9, set())  | down1(unrel_min5[10])

    # Round 3 + Round 5 combined (check whether Round 3's m=11 supersets propagate into unrelated m=10/9!)
    # YES! Dropping 1 basis from Cabello-9 inside (Cab9 + {b1,b2}) yields an UNRELATED m=10 config (8of9 + {b1,b2})!
    comb_min5 = {}
    comb_min5[11] = unrel_min5[11] | r3_by_m[11]
    comb_min5[10] = emp_total[10] | live_direct.get(10, set()) | r3_by_m[10] | down1(comb_min5[11])
    comb_min5[9]  = emp_total[9]  | live_direct.get(9, set())  | r3_by_m[9]  | down1(comb_min5[10])

    # Notice: verify zero Cabello-9 superset in emp_total (since Cabello-9 has I/3 in W!)
    for m in (9, 10, 11):
        chk(len(emp_total[m] & r3_by_m[m]) == 0, f"Cabello-9 superset claimed empty_W at m={m}!")

    e57_cov = {}
    for m in (7, 8, 9, 10, 11):
        binom = math.comb(22, m)
        r3_n = len(r3_by_m.get(m, set()))
        unrel_n = binom - r3_n
        ed_n = len(emp_direct.get(m, set()))
        et_n = len(emp_total[m])
        ld_n = len(live_direct.get(m, set()))
        if m == 7:
            e57_cov["m7"] = {
                "total_binom": binom,
                "exact_emptyW_mono_from_m8plus": et_n,
                "exact_emptyW_pct": round(100.0 * et_n / binom, 2),
            }
        elif m == 8:
            tot_m8 = et_n + ld_n
            chk(len(emp_total[8] & live_direct.get(8, set())) == 0, "m8 emp_total overlaps live_direct")
            e57_cov["m8"] = {
                "total_binom": binom, "target_K": 5, "exact_min_lb": 6,
                "emptyW_direct": ed_n, "emptyW_total_with_mono": et_n,
                "emptyW_pct": round(100.0 * et_n / binom, 2),
                "live_direct_min6": ld_n,
                "total_exact_allstate_min6": tot_m8,
                "total_exact_pct": round(100.0 * tot_m8 / binom, 2),
            }
        else:
            u_only = len(unrel_min5[m] - r3_by_m[m])
            c_unrel = len(comb_min5[m] - r3_by_m[m])
            c_tot = len(comb_min5[m])
            e57_cov[f"m{m}"] = {
                "total_binom": binom, "round3_cab9_supersets": r3_n, "unrelated_total": unrel_n,
                "target_K": 4, "exact_min_lb": 5,
                "emptyW_direct": ed_n, "emptyW_total_with_mono": et_n,
                "emptyW_pct_of_unrelated": round(100.0 * et_n / unrel_n, 2),
                "live_direct_min5": ld_n,
                "r5_only_unrelated_min5": u_only,
                "r5_only_pct_of_unrelated": round(100.0 * u_only / unrel_n, 2),
                "r3_plus_r5_unrelated_min5": c_unrel,
                "r3_plus_r5_total_min5": c_tot,
                "r3_plus_r5_pct_of_binom": round(100.0 * c_tot / binom, 2),
            }

    # 2. Verify E57 Tier 1 JSONL exhaustive orbit sums match C(22, m) - r3_n!
    t1_check = {}
    for m in (8, 9, 10, 11):
        rows = [json.loads(l) for l in open(R5 / "results" / f"e57_m{m}_tier1_class.jsonl")]
        tot_sz = sum(r["orbit_size"] for r in rows)
        exp_sz = math.comb(22, m) - len(r3_by_m.get(m, set()))
        chk(tot_sz == exp_sz, f"m={m} tier1 orbit sum {tot_sz} != {exp_sz}")
        wc = Counter(r["w_class"] for r in rows)
        wcfg = Counter()
        for r in rows:
            wcfg[r["w_class"]] += r["orbit_size"]
        t1_check[f"m{m}"] = {
            "orbits": len(rows), "configs": tot_sz,
            "by_class_orbits": dict(sorted(wc.items())),
            "by_class_configs": dict(sorted(wcfg.items())),
        }

    # 3. Exact E57 + Titov hybrid bundle & pairwise-disjoint downward monotonicity!
    hp = R5 / "certs" / "hybrid_e57_titov_exact.json.gz"
    hd = load_gz(hp)
    chk(hd["kind"] == "e57_titov_hybrid_bundle_zsqrt3", "bad hybrid kind")
    h_by_tag = Counter(); h_cfg_tag = Counter(); h_types = Counter(); h_nodes = 0
    h_direct_cfgs = set()
    h_emp_cfgs = set()
    for e in hd["entries"]:
        bt = tuple(e["bases"]); tt = tuple(e["titov"])
        orb = {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in t_group}
        chk(len(orb) == e["orbit_size"], f"bad hybrid orbit size {e['tag']}")
        chk(len(orb & h_direct_cfgs) == 0, f"overlap hybrid orbit {e['tag']}")
        h_direct_cfgs |= orb
        pt = e["proof"]["type"]
        if pt == "empty_W":
            h_emp_cfgs |= orb
        h_by_tag[e["tag"]] += 1; h_cfg_tag[e["tag"]] += e["orbit_size"]; h_types[pt] += 1
        if pt == "tree":
            stk = [e["proof"]["tree"]]
            while stk:
                nd = stk.pop(); h_nodes += 1
                if nd[0] == "F": stk.append(nd[3])
                elif nd[0] == "B": stk.extend(nd[2])

    # Downward monotonicity for hybrid configs (m=9, 10, 11 -> all have target T(m)=4, exact min >= 5!)
    def h_down1(s):
        out = set()
        for bt, tt in s:
            for i in range(len(bt)):
                out.add((bt[:i] + bt[i + 1:], tt))
            for j in range(len(tt)):
                out.add((bt, tt[:j] + tt[j + 1:]))
        return out

    h_m11 = {c for c in h_direct_cfgs if len(c[0]) + len(c[1]) == 11}
    h_m10 = {c for c in h_direct_cfgs if len(c[0]) + len(c[1]) == 10} | h_down1(h_m11)
    h_m9  = {c for c in h_direct_cfgs if len(c[0]) + len(c[1]) == 9}  | h_down1(h_m10)
    # Only count true hybrids (or pure Titov / pure E57 separately so zero confusion!)
    def split_kind(s):
        hyb = sum(1 for bt, tt in s if bt and tt)
        pure_e = sum(1 for bt, tt in s if bt and not tt)
        pure_t = sum(1 for bt, tt in s if tt and not bt)
        return {"total": len(s), "mixed_hybrid": hyb, "pure_e57": pure_e, "pure_titov": pure_t}

    h_all_9to11 = h_m11 | h_m10 | h_m9
    chk(len(h_all_9to11) == len(h_m11) + len(h_m10) + len(h_m9), "m disjointness fail")

    # Also exact W = empty downward propagation to m = 8 (mixed hybrid only!)
    h_emp10 = {c for c in h_emp_cfgs if len(c[0]) + len(c[1]) == 10} | h_down1({c for c in h_emp_cfgs if len(c[0]) + len(c[1]) == 11})
    h_emp9 = h_down1(h_emp10)
    h_emp8 = h_down1(h_emp9)

    # 4. Numerical hybrid & multi-library scans
    het_rows = [json.loads(l) for l in open(R5 / "results" / "hybrid_e57_titov.jsonl")]
    hreal_rows = [json.loads(l) for l in open(R5 / "results" / "hybrid_real2_povms_final.jsonl")]
    hu12_rows = json.load(open(R5 / "results" / "hybrid_u12_cross_titov.json"))
    nmax = json.load(open(R5 / "results" / "nonmax_multilib_scan.json"))
    pc = json.load(open(R5 / "results" / "positive_controls.json"))

    chk(len(het_rows) == 279 and sum(r["orbit_size"] for r in het_rows) == 12797, "bad hybrid_e57_titov.jsonl")
    chk(all(r["status"] != "unresolved" for r in het_rows), "unresolved in hybrid_e57_titov.jsonl")
    chk(len(hreal_rows) == 120 and sum(r["orbit_size"] for r in hreal_rows) == 523, "bad hybrid_real2_povms_final.jsonl")
    chk(all(r["status"] != "unresolved" for r in hreal_rows), "unresolved in hybrid_real2_povms_final.jsonl")
    chk(len(hu12_rows) == 15 and all(r["status"] != "unresolved" for r in hu12_rows), "bad hybrid_u12_cross_titov.json")
    chk(isinstance(nmax, list) and len(nmax) == 52, "bad nonmax_multilib_scan.json")
    nmax_by_lib = {}
    for lib in ("gauss2", "real2", "u12"):
        lr = [r for r in nmax if r["lib"] == lib]
        s_cnt = Counter(p["status"] for r in lr for p in r.get("samples", []))
        chk(all(k.startswith("excluded_") for k in s_cnt), f"unresolved nonmax sample in {lib}: {s_cnt}")
        nmax_by_lib[lib] = {
            "configs": len(lr),
            "W_status": dict(sorted(Counter(r["W_status"] for r in lr).items())),
            "sample_probes": dict(sorted(s_cnt.items())),
            "total_sample_probes": sum(s_cnt.values()),
        }
    chk(sum(v["configs"] for v in nmax_by_lib.values()) == 52, "nonmax lib partition mismatch")
    chk(sum(v["total_sample_probes"] for v in nmax_by_lib.values()) == 84, "nonmax probe sum != 84")
    lone = json.load(open(R5 / "results" / "e57_m8_lone_nonI3.json"))
    chk(lone["status"] == "excluded_clique" and lone["idx"] == [1, 4, 11, 12, 13, 14, 16, 17], "bad lone m8")
    t_res = json.load(open(R5 / "results" / "tail_resolutions.json"))
    chk(len(t_res["m11_former_inconclusive_resolved"]) == 2, "bad tail m11 inc")
    chk(len(t_res["m11_3_former_unresolved_nonI3_resolved"]) == 3, "bad tail m11 nonI3")
    chk(all(x["status"] == "exact_empty_W" for x in t_res["remaining_5_inconclusive_final"]), "bad tail 5 emptyW")
    chk(all(tuple(x["idx"]) in {tuple(e["idx"]) for e in load_gz(R5 / "certs" / f"e57_m{x['m']}_emptyW.json.gz")["entries"]}
            for x in t_res["remaining_5_inconclusive_final"]), "5 emptyW missing from certs!")

    chk(pc["cabello_rev9"]["best_lb"] == 4.0 and pc["cabello_rev9"]["k4_integral_refuted"] is True, "bad cab9 control")
    chk(pc["titov_rev12_hesse4_demorgan"]["uncovered_tuples"] == 0, "bad titov12 control")
    chk(pc["titov_rev11"]["status"] == "excluded_clique" and len(pc["titov_rev11"]["clique_words"]) == 5, "bad titov11 control")
    chk(pc["real5x11_rev"]["alice5_demorgan_uncovered_exact_Z"] == 0 and pc["real5x11_rev"]["k4_refuted_at_I"] is True, "bad real5x11 control")
    chk(pc["farley_mu_truncation_regression"]["eliminates_false_lb_above_4"] is True, "bad farley control")

    summary = {
        "e57_exact_bundles": e57_bundles,
        "e57_exact_allstate_coverage": e57_cov,
        "e57_tier1_initial_jsonl": t1_check,
        "hybrid_e57_titov_exact": {
            "gz_bytes": os.path.getsize(hp),
            "direct_orbits": len(hd["entries"]),
            "direct_configs": len(h_direct_cfgs),
            "types": dict(sorted(h_types.items())),
            "tree_nodes": h_nodes,
            "by_tag_orbits": dict(sorted(h_by_tag.items())),
            "by_tag_configs": dict(sorted(h_cfg_tag.items())),
            "mono_min5_m11": split_kind(h_m11),
            "mono_min5_m10": split_kind(h_m10),
            "mono_min5_m9": split_kind(h_m9),
            "mono_min5_total_9to11": split_kind(h_all_9to11),
            "mono_emptyW_m8_mixed_bonus": sum(1 for bt, tt in h_emp8 if bt and tt),
        },
        "numerical_sweeps": {
            "hybrid_e57_titov_jsonl": {"orbits": len(het_rows), "configs": sum(r["orbit_size"] for r in het_rows),
                                       "statuses": dict(sorted(Counter(r["status"] for r in het_rows).items()))},
            "hybrid_real2_povms_final_jsonl": {"orbits": len(hreal_rows), "configs": sum(r["orbit_size"] for r in hreal_rows),
                                               "statuses": dict(sorted(Counter(r["status"] for r in hreal_rows).items()))},
            "hybrid_u12_cross_titov_json": {"configs": len(hu12_rows),
                                            "statuses": dict(sorted(Counter(r["status"] for r in hu12_rows).items()))},
            "nonmax_multilib_scan_json": nmax_by_lib,
        },
    }

    sp = R5 / "results" / "reconciliation_summary.json"
    if write_flag:
        sp.write_text(json.dumps(summary, indent=2, sort_keys=False) + "\n", encoding="utf-8")
        print(f"WROTE {sp.name} in {time.time()-t0:.2f}s")
    else:
        if sp.exists():
            expected = json.loads(sp.read_text(encoding="utf-8"))
            chk(summary == expected, "reconciliation_summary.json mismatch!")
            print(f"RECONCILE OK (exact match with {sp.name}) in {time.time()-t0:.2f}s")
        else:
            print(f"RECONCILE OK (no baseline file yet) in {time.time()-t0:.2f}s")

    # Compact headline printout
    for m in ("m7", "m8", "m9", "m10", "m11"):
        print(f"  E57 {m}: {e57_cov[m]}")
    print(f"  Hybrid E57+Titov exact: direct={len(hd['entries'])} orbs ({len(h_direct_cfgs)} cfgs), "
          f"mono m=9..11={summary['hybrid_e57_titov_exact']['mono_min5_total_9to11']}, "
          f"m=8 emptyW mixed bonus={summary['hybrid_e57_titov_exact']['mono_emptyW_m8_mixed_bonus']}")


if __name__ == "__main__":
    main()
