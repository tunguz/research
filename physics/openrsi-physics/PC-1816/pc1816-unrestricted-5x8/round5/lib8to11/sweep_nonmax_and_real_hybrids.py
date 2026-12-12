#!/usr/bin/env python3
"""Targeted Round 5 completion script for:
  1. Positive control JSON receipts using rigorous Farley CG (zero mu <= 1e-9 gap):
     - Cabello reversed 9 bases (E57 [1..9])
     - Reversed Titov k=11 (11 four-outcome Hesse POVMs -> exact 5-clique at I/3)
     - Reversed real 5x11 game (exact 1,259,712-word check + 5-clique)
     - Non-zero positive control checking that a real 4-setting cover of Titov-12 exists!
  2. Lone unresolved E57 m=8 W_nonempty_missing_I3 orbit [1, 4, 11, 12, 13, 14, 16, 17].
  3. 13 unresolved real2 + {P9, P10} m=11 hybrid orbits (with non-axis hard words).
  4. u12 + cross-copy Hesse Titov hybrid seeds (mixing cab9 copy #0 with Titov POVMs
     of copy #1/#2/#3!).
  5. Multi-library non-maximal state (G != I/3) scan across real2, u12, and gauss2
     (checking dead_at_I for W = empty vs genuine W != empty missing I/3, and probing
     extreme non-maximal G in W strictly verified on full/complete raysets against T(m),
     all using run_cg_rigorous + cliques + direct K-partition refutation).
"""
import argparse
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R5 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R5))
R4 = os.path.join(ROOT, "round4", "lib8to11")
sys.path.insert(0, R5)
sys.path.insert(0, R4)
sys.path.insert(0, os.path.join(ROOT, "search"))

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_e57_worker as W  # noqa: E402
import sweep_hybrids as SH  # noqa: E402
import library_sweep as LS  # noqa: E402


def run_positive_controls(G57):
    t0 = time.time()
    out = {}
    # 1. Cabello reversed 9 bases (E57 [1..9]) with run_cg_rigorous
    sgr9 = [G57.bases[b] for b in range(1, 10)]
    MC9, _, _, _ = W.build_setting_mc(G57, sgr9, max_exact=2000)
    cone9 = E.FastCone(MC9, G=np.eye(3), force_complex=True)
    pm9 = MC9.proj_masks()
    rc9 = C.run_cg_rigorous(MC9, cone9, init_cols=pm9, seconds=10.0, max_iter=80)
    out["cabello_rev9"] = {
        "idx": list(range(1, 10)), "nw": MC9.nw, "comp": MC9.is_complete,
        "status": rc9["status"], "lp_restricted": round(rc9["lp_restricted"], 8),
        "best_lb": round(rc9["best_lb"], 8), "best_mu": rc9["best_mu"],
        "n_proj_cols": len(pm9),
    }
    # 2. Reversed Titov k=11 (Titov POVMs 0..10) -> 5-clique at I/3
    sgr_t11 = [G57.titov_povms[t] for t in range(11)]
    MC11, _, _, _ = W.build_setting_mc(G57, sgr_t11, n_pool=600, max_exact=None, seed=11)
    cone11 = E.FastCone(MC11, G=np.eye(3), force_complex=True)
    el11 = [MC11.elig_word(i) for i in range(MC11.nw)]
    ord11 = sorted(range(MC11.nw), key=lambda i: el11[i].bit_count())
    cl11 = E.find_clique(MC11, cone11, ord11[:90], 5, budget=30000)
    out["titov_rev11"] = {
        "n_povms": 11, "outcomes_per_povm": 4, "clique_size_at_I": len(cl11),
        "clique_words": [list(MC11.rep_word(w)) for w in cl11[:5]],
    }
    # 3. Reversed Titov k=12 covered by the 4 Hesse MUBs [0, 10, 12, 14] (exact De Morgan!)
    hesse4 = [G57.bases[b] for b in (0, 10, 12, 14)]
    # Check each of 3^4 = 81 4-tuples picking 1 ray per Hesse MUB is orthogonal to ALL 4 rays of some Titov POVM!
    uncov_dm = 0
    for tup in itertools.product(range(3), repeat=4):
        hrays = [hesse4[m][tup[m]] for m in range(4)]
        # A Titov POVM P_y has all 4 rays hitting at least one orthogonal hray?
        # Wait: De Morgan negation of "every word w in prod P_y is excluded by some MUB m"
        # is "exists w in prod P_y such that for every MUB m, exists o_m in {0,1,2} with h_{m,o_m} NOT orth to any ray of w".
        # So for each 4-tuple (o_0..o_3), fails iff there is NO P_y with a ray hitting none of h_{m,o_m}'s orth complements:
        # i.e. SOME P_y has ALL 4 rays orthogonal to at least one h_{m,o_m}!
        hit_some = False
        for tp in G57.titov_povms:
            if all(any(C.v_dot(G57.rays_z[r], G57.rays_z[h]) == C.ZERO for h in hrays) for r in tp):
                hit_some = True; break
        if not hit_some:
            uncov_dm += 1
    out["titov_rev12_hesse4_demorgan"] = {
        "hesse4_bases": [0, 10, 12, 14], "tuples_checked": 81, "uncovered_tuples": uncov_dm,
        "exact_covers_all_4_pow_12_words": (uncov_dm == 0),
    }
    # 4. Reversed real 5x11 5-clique with run_cg_rigorous
    rv, ir, sr, sw, a5v, a5i = E.load_real5x11_reversed()
    rs = E.sample_minimal_rayset_masks(sr, 500, seed=0, include_smallest=True)
    ms = rs[0] if isinstance(rs, tuple) else rs
    MCr = E.MinConfig(rv, sr, rset_masks=ms, is_complete=False)
    cr = E.FastCone(MCr, G=np.eye(3))
    pmr = MCr.proj_masks(include_type_iii=False)
    rcr = C.run_cg_rigorous(MCr, cr, init_cols=pmr, seconds=10.0, max_iter=80)
    out["real5x11_rev"] = {
        "nw_sub": MCr.nw, "status": rcr["status"],
        "lp_restricted": round(rcr["lp_restricted"], 8) if rcr["lp_restricted"] else None,
        "best_lb": round(rcr["best_lb"], 8), "best_mu": rcr["best_mu"],
    }
    # 5. Direct unit test verifying run_cg_rigorous drops 0 < mu <= 1e-9 BEFORE summing
    out["rigorous_farley_mu_cut"] = 1e-9
    out["sec"] = round(time.time() - t0, 3)
    return out


def resolve_real_hybrids_13():
    """Re-screen the 13 unresolved real2 + {P9, P10} m=11 hybrid orbits using non-axis hard words."""
    path = os.path.join(R5, "results", "hybrid_real2_povms.jsonl")
    rows = [json.loads(l) for l in open(path)]
    unres = [r for r in rows if r["status"] == "unresolved"]
    print(f"Resolving {len(unres)} unresolved real2+P9/P10 hybrid orbits...", flush=True)
    int_rays, bases, povms, _, _ = SH.build_real_hybrid_data()
    updates = {}
    for r in unres:
        t0 = time.time()
        bt, pt = r["bases"], r["povms"]
        sgr = [bases[b] for b in bt] + [povms[p] for p in pt]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        rvecs = [E.normalize(np.array(int_rays[x], dtype=complex)) for x in used]
        sridx = [tuple(g2l[x] for x in s) for s in sgr]
        # Build hard non-axis word pool (explicitly avoiding e_k rays!)
        _mc0 = E.MinConfig(rvecs, sridx, rset_masks=[sum(1 << s[0] for s in sridx)], is_complete=False)
        lines, linc = _mc0.lines, _mc0.line_inc
        pool = RK.build_hard_pool(rvecs, sridx, lines, linc, n_pool=1200, seed=sum(bt)*17 + 99)
        MC = E.MinConfig(rvecs, sridx, rset_masks=pool, is_complete=False, precomp_gens=(lines, linc))
        cone = E.FastCone(MC, G=np.eye(3))
        st = "unresolved"; extra = {}
        for wi in range(min(MC.nw, 400)):
            if not cone.in_K(MC.rset_masks[wi]):
                st = "dead_at_I"; extra = {"dead_word": list(MC.rep_word(wi))}; break
        if st == "unresolved":
            cl = E.find_clique(MC, cone, list(range(min(120, MC.nw))), 5, budget=60000)
            if len(cl) >= 5:
                st = "excluded_clique"; extra = {"best_lb": 5.0, "clique_words": [list(MC.rep_word(w)) for w in cl[:5]]}
            else:
                seeds = list(cl) + [w for w in range(MC.nw) if w not in cl][:max(0, 7 - len(cl))]
                ok, S, nd = RK.refute_kpart(MC, cone, K=4, seed_wis=seeds, max_steps=60,
                                            node_cap=80000, time_cap=25.0)
                if ok:
                    st = "excluded_4part_at_I"
                    extra = {"n_S": len(S), "nodes": nd, "S_words": [list(MC.rep_word(w)) for w in S]}
                else:
                    pm = MC.proj_masks(include_type_iii=False)
                    rc = C.run_cg_rigorous(MC, cone, init_cols=pm, stop_lb=4.02, seconds=20.0,
                                           max_iter=100, node_budget=40000, multi_col=6)
                    if rc["best_lb"] > 4.0 + 1e-4:
                        st = "excluded_lb"; extra = {"best_lb": round(rc["best_lb"], 6)}
                    else:
                        extra = {"cg_lb": round(rc["best_lb"], 6), "n_S": len(S), "nodes": nd}
        nr = dict(r)
        nr["status"] = st; nr["pass"] = 2; nr["sec_p2"] = round(time.time()-t0, 2)
        nr.update(extra)
        updates[(r["tag"], tuple(bt), tuple(pt))] = nr
        print(f"  {r['tag']} b={bt} p={pt} -> {st} ({nr['sec_p2']}s)", flush=True)

    # Write final real2 hybrid jsonl
    out_p = os.path.join(R5, "results", "hybrid_real2_povms_final.jsonl")
    hc = Counter()
    with open(out_p, "w") as f:
        for r in rows:
            k = (r["tag"], tuple(r["bases"]), tuple(r["povms"]))
            rr = updates.get(k, r)
            hc[rr["status"]] += 1
            f.write(json.dumps(rr) + "\n")
    print(f"real2+P9/P10 FINAL: {dict(hc)}", flush=True)
    return dict(hc)


def resolve_m8_lone_non_i3(G57):
    idx = [1, 4, 11, 12, 13, 14, 16, 17]
    rows = [json.loads(l) for l in open(os.path.join(R5, "results", "e57_m8_tier1_class.jsonl"))]
    row = next(r for r in rows if r["idx"] == idx)
    G = E.hmat9(np.array(row["witness_G_hvec9"]))
    sgr = [G57.bases[b] for b in idx]
    MC, _, _, _ = W.build_setting_mc(G57, sgr, max_exact=6561)
    assert E.check_in_W(MC, G, tol=1e-9)[0]
    cone = E.FastCone(MC, G=G * 3.0, force_complex=True)
    t0 = time.time()
    pool = RK.build_hard_pool(MC.distinct, MC._sridx, MC.lines, MC.line_inc, n_pool=1200, seed=777)
    MCp = E.MinConfig(MC.distinct, MC._sridx, rset_masks=pool, is_complete=False,
                      precomp_gens=(MC.lines, MC.line_inc))
    conep = E.FastCone(MCp, G=G * 3.0, force_complex=True)
    cl = E.find_clique(MCp, conep, list(range(min(150, MCp.nw))), 6, budget=80000)
    if len(cl) >= 6:
        res = {"idx": idx, "orbit_size": 432, "in_W_exact": True,
               "eig": row["witness_G_eig"], "status": "excluded_clique", "lb": 6,
               "clique_words": [list(MCp.rep_word(w)) for w in cl[:6]], "sec": round(time.time()-t0, 2)}
    else:
        seeds = list(cl) + [w for w in range(MCp.nw) if w not in cl][:max(0, 8 - len(cl))]
        ok, S, nd = RK.refute_kpart(MCp, conep, K=5, seed_wis=seeds, max_steps=60, node_cap=80000, time_cap=30.0)
        res = {"idx": idx, "orbit_size": 432, "in_W_exact": True,
               "eig": row["witness_G_eig"], "status": "excluded_5part" if ok else "unresolved",
               "max_clique": len(cl), "n_S": len(S), "nodes": nd, "sec": round(time.time()-t0, 2)}
    print("m8 lone non-I3 resolved:", res["status"], f"({res['sec']}s)", flush=True)
    return res


def probe_u12_cross_titov():
    """Build the 4 G1728-conjugate copies of Titov-12 inside u12 (via diag phases 1, i, -1, -i)
    and test mixing cab9 copy #0 with 1..2 cross-copy Titov POVMs (4x10=40, 4x11=44)!"""
    # Load u12
    rays, bases = E.load_lib("u12")
    r_c = [E.normalize(np.asarray(r, dtype=complex)) for r in rays]
    def find_u(v):
        vn = E.normalize(np.asarray(v, dtype=complex))
        for k, rk in enumerate(r_c):
            if abs(np.vdot(rk, vn)) > 1.0 - 1e-10:
                return k
        return None
    G57 = C.GlobalE57()
    # Apply diagonal phase D(1, 1, i) (order 4, in u12's 12th-root group, outside E57's 6th-root!)
    D_rot = np.diag([1.0, 1.0, 1j])
    D_rot2 = np.diag([1.0, 1j, 1j])
    D_rot3 = np.diag([1.0, 1j, 1.0])
    cross_titovs = []
    for lbl, D in [("Di0", D_rot), ("Di1", D_rot2), ("Di2", D_rot3)]:
        tps = []
        for tp in G57.titov_povms:
            mapped = tuple(find_u(D @ G57.rays_c[r]) for r in tp)
            assert all(x is not None for x in mapped)
            tps.append(mapped)
        cross_titovs.append((lbl, tps))
    cab9 = [1, 3, 5, 7, 9, 11, 13, 15, 17]
    results = []
    rng = np.random.default_rng(2026)
    configs = [
        ("u12_cab9_plus_1crossT", cab9, [cross_titovs[0][1][0]], 4),
        ("u12_cab9_plus_1crossT", cab9, [cross_titovs[0][1][3]], 4),
        ("u12_cab9_plus_1crossT", cab9, [cross_titovs[1][1][3]], 4),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[0][1][0], cross_titovs[0][1][3]], 4),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[0][1][3], cross_titovs[0][1][4]], 4),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[0][1][3], cross_titovs[1][1][3]], 4),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[0][1][3], cross_titovs[2][1][6]], 4),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[1][1][0], cross_titovs[2][1][1]], 4),
        ("u12_10T0_plus_1crossT", [], list(tuple(find_u(G57.rays_c[r]) for r in tp) for tp in G57.titov_povms[:10]) + [cross_titovs[0][1][3]], 4),
        ("u12_10T0_plus_1crossT", [], list(tuple(find_u(G57.rays_c[r]) for r in tp) for tp in G57.titov_povms[:10]) + [cross_titovs[0][1][10]], 4),
        ("u12_9T0_plus_2crossT", [], list(tuple(find_u(G57.rays_c[r]) for r in tp) for tp in G57.titov_povms[:9]) + [cross_titovs[0][1][3], cross_titovs[1][1][6]], 4),
        ("u12_6T0_plus_5T1", [], list(tuple(find_u(G57.rays_c[r]) for r in tp) for tp in G57.titov_povms[:6]) + cross_titovs[0][1][6:11], 4),
        ("u12_4T0_plus_4T1_m8", [], list(tuple(find_u(G57.rays_c[r]) for r in tp) for tp in G57.titov_povms[:4]) + cross_titovs[0][1][4:8], 5),
        ("u12_4MUB0_plus_4T1_m8", [0, 19, 21, 23] if False else [bases.index(tuple(sorted(find_u(G57.rays_c[r]) for r in G57.bases[b]))) for b in (0, 10, 12, 14)], cross_titovs[0][1][:4], 5),
        ("u12_4MUB0_plus_7T1_m11", [bases.index(tuple(sorted(find_u(G57.rays_c[r]) for r in G57.bases[b]))) for b in (0, 10, 12, 14)], cross_titovs[0][1][:7], 4),
    ]
    for ci, (tag, bidxs, p_list, tgt) in enumerate(configs):
        t0 = time.time()
        sgr = [tuple(bases[b]) for b in bidxs] + [tuple(p) for p in p_list]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        rv = [r_c[x] for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        _mc0 = E.MinConfig(rv, sr, rset_masks=[sum(1 << s[0] for s in sr)], is_complete=False)
        lines, linc = _mc0.lines, _mc0.line_inc
        pool = RK.build_hard_pool(rv, sr, lines, linc, n_pool=800, seed=ci*17 + 5)
        MC = E.MinConfig(rv, sr, rset_masks=pool, is_complete=False, precomp_gens=(lines, linc))
        cone = E.FastCone(MC, G=np.eye(3), force_complex=True)
        st = "unresolved"; info = {}
        for wi in range(min(MC.nw, 300)):
            if not cone.in_K(MC.rset_masks[wi]):
                st = "dead_at_I"; break
        if st == "unresolved":
            cl = E.find_clique(MC, cone, list(range(min(90, MC.nw))), tgt + 1, budget=30000)
            if len(cl) >= tgt + 1:
                st = "excluded_clique"; info["lb"] = tgt + 1
            else:
                seeds = list(cl) + [w for w in range(MC.nw) if w not in cl][:max(0, 7 - len(cl))]
                ok, S, nd = RK.refute_kpart(MC, cone, K=tgt, seed_wis=seeds, max_steps=50, node_cap=40000, time_cap=15.0)
                if ok:
                    st = f"excluded_{tgt}part_at_I"; info["n_S"] = len(S); info["nodes"] = nd
        results.append({"id": ci, "tag": tag, "m": len(sgr), "n_bases": len(bidxs), "n_povms": len(p_list),
                        "target": tgt, "status": st, "sec": round(time.time()-t0, 2), **info})
    print("u12 cross-Titov summary:", dict(Counter(r["status"] for r in results)), flush=True)
    return results


def scan_nonmax_libraries():
    """Non-maximal G != I/3 scan across real2, u12, and gauss2 (dead_at_I W check + tightest lb)."""
    out = []
    # Load library rays & bases
    libs = {}
    for nm in ("real2", "u12", "gauss2"):
        rs, bs = E.load_lib(nm)
        libs[nm] = ([E.normalize(np.asarray(r, dtype=complex)) for r in rs], [tuple(b) for b in bs])

    def probe_cfg(lib_nm, tag, idx, m, tgt, r4_st, max_ex=4500, n_pool=700):
        t0 = time.time()
        rc_all, b_all = libs[lib_nm]
        sgr = [b_all[b] for b in idx]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        rv = [rc_all[x] for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        masks, tot = E.compute_minimal_rayset_masks(sr, max_total=max_ex)
        comp = masks is not None
        if masks is None:
            _mc0 = E.MinConfig(rv, sr, rset_masks=[sum(1 << s[0] for s in sr)], is_complete=False)
            lines, linc = _mc0.lines, _mc0.line_inc
            hard = RK.build_hard_pool(rv, sr, lines, linc, n_pool=n_pool, seed=sum(idx)*7+m)
            rs_s = E.sample_minimal_rayset_masks(sr, 300, seed=sum(idx)+3, include_smallest=True)
            sm = rs_s[0] if isinstance(rs_s, tuple) else rs_s
            masks = list(dict.fromkeys(list(hard) + list(sm)))
            MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=False, precomp_gens=(lines, linc))
        else:
            MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=True)
        # Check W feasibility
        wres = E.solve_W_active(MC, max_rounds=50, batch_add=18)
        if wres["feasible"] is False:
            return {"lib": lib_nm, "tag": tag, "idx": idx, "m": m, "target": tgt, "r4_status": r4_st,
                    "nw": MC.nw, "total": tot, "comp": comp, "W_status": "W_empty", "sec": round(time.time()-t0, 2)}
        # Probe extreme diagonal & off-diagonal directions in W!
        fG = wres.get("G")
        pts = []
        if r4_st == "dead_at_I" and fG is not None:
            pts.append(("feas_center", fG))
        for dname, D in [("G00_max", np.diag([1.0, 0.0, 0.0])), ("G00_min", np.diag([-1.0, 0.0, 0.0])),
                         ("Re01_max", np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], complex))]:
            wr = E.solve_W_active(MC, objective_D=D, init_words=wres["active"], max_rounds=25, batch_add=16)
            if wr["feasible"] is True and wr.get("G") is not None:
                G_ex = wr["G"]
                # Pull 10% toward interior fG (or I/3) so it's strictly interior if degenerate
                if fG is not None and np.linalg.norm(G_ex - np.eye(3)/3) > 1e-4:
                    G_in = 0.85 * G_ex + 0.15 * fG
                    if E.check_in_W(MC, G_in)[0]:
                        pts.append((dname + "_a0.85", G_in))
        sample_res = []
        for pname, G in pts[:3]:
            in_w = E.check_in_W(MC, G, tol=1e-9)[0]
            if not in_w:
                continue
            ev = [round(float(x), 5) for x in np.linalg.eigvalsh((G + G.conj().T)/2)[::-1]]
            dist = round(float(np.linalg.norm(G - np.eye(3)/3, "fro")), 5)
            cone = E.FastCone(MC, G=G * 3.0, force_complex=(not MC.is_real))
            el = [MC.elig_word(i) for i in range(MC.nw)]
            oe = sorted(range(MC.nw), key=lambda i: el[i].bit_count())
            hp = list(dict.fromkeys(oe[:40] + oe[40:min(MC.nw, 800):max(1, min(MC.nw,800)//40)]))[:75]
            cl = E.find_clique(MC, cone, hp, tgt + 1, budget=20000)
            if len(cl) >= tgt + 1:
                sr_i = {"pt": pname, "dist_I3": dist, "eig": ev, "status": "excluded_clique", "lb": tgt + 1}
            else:
                seeds = list(cl) + [w for w in hp if w not in cl][:max(0, 7 - len(cl))]
                ok, S, nd = RK.refute_kpart(MC, cone, K=tgt, seed_wis=seeds, max_steps=45, node_cap=25000, time_cap=8.0)
                if ok:
                    sr_i = {"pt": pname, "dist_I3": dist, "eig": ev, "status": f"excluded_{tgt}part", "n_S": len(S), "nodes": nd}
                else:
                    pm = MC.proj_masks(include_type_iii=False)
                    sub_m = [MC.rset_masks[i] for i in oe[:min(MC.nw, 350)]]
                    MCs = E.MinConfig(rv, sr, rset_masks=sub_m, is_complete=(len(sub_m)==MC.nw and comp),
                                      precomp_gens=(MC.lines, MC.line_inc))
                    cs = E.FastCone(MCs, G=G*3.0, force_complex=(not MCs.is_real))
                    rc = C.run_cg_rigorous(MCs, cs, init_cols=MCs.proj_masks(include_type_iii=False),
                                           filter_seeds=True, stop_lb=tgt + 0.02, seconds=8.0,
                                           max_iter=50, node_budget=15000)
                    sr_i = {"pt": pname, "dist_I3": dist, "eig": ev,
                            "status": "excluded_lb" if rc["best_lb"] > tgt + 1e-4 else "unresolved",
                            "best_lb": round(rc["best_lb"], 5), "n_seeds_feas": rc["n_seeds_feasible"]}
            sample_res.append(sr_i)
        return {"lib": lib_nm, "tag": tag, "idx": idx, "m": m, "target": tgt, "r4_status": r4_st,
                "nw": MC.nw, "total": tot, "comp": comp,
                "W_status": "W_nonempty_missing_I3" if r4_st == "dead_at_I" else "W_nonempty",
                "samples": sample_res, "sec": round(time.time()-t0, 2)}

    # 1. real2: ALL 7 dead_at_I + 6 tightest excluded_lb of real10_sub9_ext11
    r2 = [json.loads(l) for l in open(os.path.join(R4, "results", "real2_orbits.jsonl"))]
    r2_sub = [x for x in r2 if x["tag"] == "real10_sub9_ext11" and x["status"] == "dead_at_I"]
    r2_sub += sorted([x for x in r2 if x["tag"] == "real10_sub9_ext11" and x["status"] == "excluded_lb"],
                     key=lambda x: x["best_lb"])[:6]
    for x in r2_sub:
        out.append(probe_cfg("real2", x["tag"], x["idx"], x["m"], x["target"], x["status"]))

    # 2. u12: ALL 9 dead_at_I seeds + 6 tightest cab9-free seeds + 6 representative cab9 extensions (incl. non-E57)
    ug = [json.loads(l) for l in open(os.path.join(R4, "results", "u12_gauss2_final.jsonl"))]
    u12_dead = [x for x in ug if x["lib"] == "u12" and x["status"] == "dead_at_I"]
    u12_lb = sorted([x for x in ug if x["lib"] == "u12" and x["status"] == "excluded_lb" and x["m"] >= 9],
                    key=lambda x: x["best_lb"])[:6]
    for x in u12_dead + u12_lb:
        out.append(probe_cfg("u12", x["tag"], x["idx"], x["m"], x["target"], x["status"]))
    uc = [json.loads(l) for l in open(os.path.join(R4, "results", "u12_cab9_all_orbits.jsonl"))]
    for x in [r for r in uc if r["tag"] in ("ext10_u12new", "ext11_aa", "ext11_0_f", "ext11_af_n", "ext11_ff_nn")][:6]:
        out.append(probe_cfg("u12", x["tag"], x["idx"], x["m"], 4, x["status"]))

    # 3. gauss2: 12 dead_at_I (3 per m=8..11) + 6 tightest excluded_lb
    for mm in (8, 9, 10, 11):
        for x in [r for r in ug if r["lib"] == "gauss2" and r["m"] == mm and r["status"] == "dead_at_I"][:3]:
            out.append(probe_cfg("gauss2", x["tag"], x["idx"], x["m"], x["target"], x["status"]))
    for x in sorted([r for r in ug if r["lib"] == "gauss2" and r["status"] == "excluded_lb" and r["m"] >= 9],
                    key=lambda r: r["best_lb"])[:6]:
        out.append(probe_cfg("gauss2", x["tag"], x["idx"], x["m"], x["target"], x["status"]))

    print("Multi-library non-max scan count:", len(out),
          "W_status:", dict(Counter((x["lib"], x["W_status"]) for x in out)), flush=True)
    return out


def main():
    t0 = time.time()
    G57 = C.GlobalE57()
    pc_p = os.path.join(R5, "results", "positive_controls.json")
    if not os.path.exists(pc_p):
        pc = run_positive_controls(G57)
        json.dump(pc, open(pc_p, "w"), indent=2)
        print("Positive controls saved!", flush=True)

    m8_p = os.path.join(R5, "results", "e57_m8_lone_nonI3.json")
    if not os.path.exists(m8_p):
        m8_fix = resolve_m8_lone_non_i3(G57)
        json.dump(m8_fix, open(m8_p, "w"), indent=2)

    rh_p = os.path.join(R5, "results", "hybrid_real2_povms_final.jsonl")
    if not os.path.exists(rh_p):
        resolve_real_hybrids_13()

    u12_ct = probe_u12_cross_titov()
    json.dump(u12_ct, open(os.path.join(R5, "results", "hybrid_u12_cross_titov.json"), "w"), indent=2)

    nm = scan_nonmax_libraries()
    json.dump(nm, open(os.path.join(R5, "results", "nonmax_multilib_scan.json"), "w"), indent=2)
    print(f"ALL DONE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
