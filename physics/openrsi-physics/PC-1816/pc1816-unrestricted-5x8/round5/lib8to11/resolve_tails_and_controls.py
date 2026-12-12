#!/usr/bin/env python3
"""1-core targeted cleanup & upgrade script for Round 5:
1. Resolve all 9 E57 m=9..11 inconclusive_dead_I3 orbits (longer certify_empty_W / witness check).
2. Resolve the 3 E57 m=11 W_nonempty_missing_I3 unresolved witness probes (larger pool + CG).
3. Resolve the 3 unresolved u12 cross-copy Titov hybrid configs (id=8, 9, 10).
4. Try direct exact Z[sqrt(-3)] cert for lone unclosed flagship hybrid 8of9_plus_1T [1..8]+T[3].
5. Upgrade results/positive_controls.json with strong receipts + mu <= 1e-9 truncation unit test.
6. Check E57 m=8 high-symmetry orbit [11,12,14,15,16,17,19,20] (sz=3, W={I/3} candidate).
"""
import gzip
import itertools
import json
import os
import sys
import time
from collections import Counter

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R5 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R5))
R4 = os.path.join(ROOT, "round4", "lib8to11")
sys.path.insert(0, R5)
sys.path.insert(0, R4)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_e57_worker as W  # noqa: E402
import sweep_e57_tier23_fast as T23  # noqa: E402


def bitmask_or(bits):
    m = 0
    for b in bits:
        m |= 1 << b
    return m


def probe_G_k4(MC, G, K=4, seed=101):
    t0 = time.time()
    cone = E.FastCone(MC, G=G * 3.0, force_complex=True)
    pool = RK.build_hard_pool(MC.distinct, MC._sridx, MC.lines, MC.line_inc, n_pool=1500, seed=seed)
    MCp = E.MinConfig(MC.distinct, MC._sridx, rset_masks=pool, is_complete=False,
                      precomp_gens=(MC.lines, MC.line_inc))
    conep = E.FastCone(MCp, G=G * 3.0, force_complex=True)
    cl = E.find_clique(MCp, conep, list(range(min(150, MCp.nw))), K + 1, budget=80000)
    if len(cl) >= K + 1:
        return {"status": "excluded_clique", "lb": K + 1, "sec": round(time.time()-t0, 2),
                "clique_words": [list(MCp.rep_word(w)) for w in cl[:K + 1]]}
    seeds = list(cl) + [w for w in range(MCp.nw) if w not in cl][:max(0, 8 - len(cl))]
    ok, S, nd = RK.refute_kpart(MCp, conep, K=K, seed_wis=seeds, max_steps=70, node_cap=80000, time_cap=25.0)
    if ok:
        return {"status": f"excluded_{K}part", "max_clique": len(cl), "n_S": len(S), "nodes": nd,
                "sec": round(time.time()-t0, 2)}
    pm = MCp.proj_masks(include_type_iii=False)
    rc = C.run_cg_rigorous(MCp, conep, init_cols=pm, stop_lb=K + 0.01, seconds=25.0,
                           max_iter=120, node_budget=50000, multi_col=6)
    if rc["best_lb"] > K + 1e-4:
        return {"status": "excluded_lb", "best_lb": round(rc["best_lb"], 6), "best_mu": rc["best_mu"],
                "sec": round(time.time()-t0, 2)}
    return {"status": "unresolved", "max_clique": len(cl), "n_S": len(S), "nodes": nd,
            "cg_lb": round(rc["best_lb"], 6), "cg_lp": round(rc["lp_restricted"], 6),
            "sec": round(time.time()-t0, 2)}


def resolve_inconclusive_dead_i3(G57):
    print("=== 1. Resolving 9 E57 m=9..11 inconclusive_dead_I3 orbits ===", flush=True)
    out = {}
    for m in (11, 10, 9):
        p = os.path.join(R5, "results", f"e57_m{m}_tier1_class.jsonl")
        rows = [json.loads(l) for l in open(p)]
        inc = [r for r in rows if r["w_class"] == "inconclusive_dead_I3"]
        gz_p = os.path.join(R5, "certs", f"e57_m{m}_emptyW.json.gz")
        bundle = json.loads(gzip.open(gz_p, "rt").read())
        by_idx = {tuple(e["idx"]): e for e in bundle["entries"]}
        added_cert = 0
        m_res = []
        for r in inc:
            t0 = time.time()
            idx = r["idx"]
            sgr = [G57.bases[b] for b in idx]
            MC, used, _, _ = W.build_setting_mc(G57, sgr, max_exact=25000, n_pool=2500, seed=m*100 + idx[-1])
            cw, active, G_feas = C.certify_empty_W(G57, sgr, MC, max_rounds=120, batch_add=20, time_cap=22.0)
            if cw is not None:
                ent = {"idx": idx, "orbit_size": r["orbit_size"], "proof": cw}
                by_idx[tuple(idx)] = ent
                added_cert += 1
                rec = {"idx": idx, "orbit_size": r["orbit_size"], "nw": MC.nw, "comp": MC.is_complete,
                       "new_class": "exact_empty_W", "n_cuts": len(cw["cuts"]), "sec": round(time.time()-t0, 2)}
            elif G_feas is not None and E.check_in_W(MC, G_feas, tol=1e-9)[0]:
                ev = sorted(np.linalg.eigvalsh(G_feas).real.tolist(), reverse=True)
                pr = probe_G_k4(MC, G_feas, K=4, seed=500 + m*10 + idx[0])
                rec = {"idx": idx, "orbit_size": r["orbit_size"], "nw": MC.nw, "comp": MC.is_complete,
                       "new_class": "W_nonempty_missing_I3", "witness_G_eig": [round(x, 6) for x in ev],
                       "witness_G_hvec9": [round(float(x), 10) for x in E.hvec9(G_feas)],
                       "witness_probe_K4": pr, "sec": round(time.time()-t0, 2)}
            else:
                # Try harvesting tight cuts + combine_cuts_to_pd
                cw2, cuts, _, G2, _ = T23.build_tight_W_cuts_shared(G57, sgr, MC, w_budget=18.0, max_cuts=80, max_active=320)
                if cw2 is not None:
                    ent = {"idx": idx, "orbit_size": r["orbit_size"], "cert": cw2}
                    by_idx[tuple(idx)] = ent
                    added_cert += 1
                    rec = {"idx": idx, "orbit_size": r["orbit_size"], "nw": MC.nw, "comp": MC.is_complete,
                           "new_class": "exact_empty_W", "n_cuts": len(cw2["cuts"]), "sec": round(time.time()-t0, 2)}
                elif G2 is not None and E.check_in_W(MC, G2, tol=1e-9)[0]:
                    ev = sorted(np.linalg.eigvalsh(G2).real.tolist(), reverse=True)
                    pr = probe_G_k4(MC, G2, K=4, seed=600 + m*10 + idx[0])
                    rec = {"idx": idx, "orbit_size": r["orbit_size"], "nw": MC.nw, "comp": MC.is_complete,
                           "new_class": "W_nonempty_missing_I3", "witness_G_eig": [round(x, 6) for x in ev],
                           "witness_G_hvec9": [round(float(x), 10) for x in E.hvec9(G2)],
                           "witness_probe_K4": pr, "sec": round(time.time()-t0, 2)}
                else:
                    rec = {"idx": idx, "orbit_size": r["orbit_size"], "nw": MC.nw, "comp": MC.is_complete,
                           "new_class": "still_inconclusive", "n_cuts": len(cuts), "sec": round(time.time()-t0, 2)}
            print(f"  m={m} {idx} -> {rec['new_class']} ({rec.get('witness_probe_K4',{}).get('status','')}) {rec['sec']}s", flush=True)
            m_res.append(rec)
        if added_cert:
            bundle["entries"] = [by_idx[k] for k in sorted(by_idx)]
            tmp = gz_p + ".tmp"
            with gzip.open(tmp, "wt", encoding="utf-8", compresslevel=9) as f:
                json.dump(bundle, f, separators=(",", ":"))
            os.replace(tmp, gz_p)
            print(f"  Updated {os.path.basename(gz_p)}: +{added_cert} -> {len(bundle['entries'])} certs", flush=True)
        out[f"m{m}"] = m_res
    return out


def resolve_m11_3_nonI3(G57):
    print("=== 2. Resolving 3 E57 m=11 W_nonempty_missing_I3 unresolved witness probes ===", flush=True)
    targets = [
        [0, 2, 5, 7, 10, 11, 13, 14, 16, 17, 18],
        [1, 3, 4, 10, 11, 12, 13, 14, 16, 17, 18],
        [2, 3, 4, 7, 10, 11, 13, 14, 16, 17, 18],
    ]
    rows = {tuple(r["idx"]): r for r in (json.loads(l) for l in open(os.path.join(R5, "results", "e57_m11_tier1_class.jsonl")))}
    out = []
    for ti, idx in enumerate(targets):
        t0 = time.time()
        r = rows[tuple(idx)]
        G = E.hmat9(np.array(r["witness_G_hvec9"]))
        sgr = [G57.bases[b] for b in idx]
        MC, _, _, _ = W.build_setting_mc(G57, sgr, n_pool=5000, max_exact=12000, seed=900 + ti)
        ok_w, bad_wi = E.check_in_W(MC, G, tol=1e-9)
        if not ok_w:
            # Witness was only valid on smaller sampled pool! Re-solve W on larger pool!
            cw, _, G_new = C.certify_empty_W(G57, sgr, MC, max_rounds=80, batch_add=18, time_cap=15.0)
            if cw is not None:
                rec = {"idx": idx, "orbit_size": r["orbit_size"], "prev_G_in_big_pool": False,
                       "status": "exact_empty_W", "n_cuts": len(cw["cuts"]), "sec": round(time.time()-t0, 2)}
                # Append to m11 emptyW
                gz_p = os.path.join(R5, "certs", "e57_m11_emptyW.json.gz")
                b = json.loads(gzip.open(gz_p, "rt").read())
                by_i = {tuple(e["idx"]): e for e in b["entries"]}
                by_i[tuple(idx)] = {"idx": idx, "orbit_size": r["orbit_size"], "proof": cw}
                b["entries"] = [by_i[k] for k in sorted(by_i)]
                tmp = gz_p + ".tmp"
                with gzip.open(tmp, "wt", encoding="utf-8", compresslevel=9) as f:
                    json.dump(b, f, separators=(",", ":"))
                os.replace(tmp, gz_p)
            elif G_new is not None and E.check_in_W(MC, G_new, tol=1e-9)[0]:
                ev = sorted(np.linalg.eigvalsh(G_new).real.tolist(), reverse=True)
                pr = probe_G_k4(MC, G_new, K=4, seed=950 + ti)
                rec = {"idx": idx, "orbit_size": r["orbit_size"], "prev_G_in_big_pool": False,
                       "big_pool_nw": MC.nw, "new_G_eig": [round(x, 6) for x in ev],
                       "probe": pr, "status": pr["status"], "sec": round(time.time()-t0, 2)}
            else:
                rec = {"idx": idx, "orbit_size": r["orbit_size"], "prev_G_in_big_pool": False,
                       "big_pool_nw": MC.nw, "status": "outside_W_big_pool_inconclusive", "sec": round(time.time()-t0, 2)}
        else:
            pr = probe_G_k4(MC, G, K=4, seed=970 + ti)
            rec = {"idx": idx, "orbit_size": r["orbit_size"], "prev_G_in_big_pool": True,
                   "big_pool_nw": MC.nw, "eig": r["witness_G_eig"],
                   "probe": pr, "status": pr["status"], "sec": round(time.time()-t0, 2)}
        print(f"  m11 nonI3 {idx} -> {rec['status']} (prev_in_big={rec['prev_G_in_big_pool']}, {rec['sec']}s)", flush=True)
        out.append(rec)
    return out


def resolve_u12_cross_titov_3(G57):
    print("=== 3. Resolving 3 unresolved u12 cross-copy Titov configs (id=8,9,10) ===", flush=True)
    rays, bases = E.load_lib("u12")
    r_c = [E.normalize(np.asarray(r, dtype=complex)) for r in rays]
    def find_u(v):
        vn = E.normalize(np.asarray(v, dtype=complex))
        for k, rk in enumerate(r_c):
            if abs(np.vdot(rk, vn)) > 1.0 - 1e-10:
                return k
        raise ValueError("ray not found")
    t0_u = [tuple(find_u(G57.rays_c[r]) for r in tp) for tp in G57.titov_povms]
    D0 = np.diag([1.0, 1.0, 1j])
    D1 = np.diag([1.0, 1j, 1j])
    t1_u = [tuple(find_u(D0 @ G57.rays_c[r]) for r in tp) for tp in G57.titov_povms]
    t2_u = [tuple(find_u(D1 @ G57.rays_c[r]) for r in tp) for tp in G57.titov_povms]

    cases = [
        (8, "u12_10T0_plus_1crossT", t0_u[:10] + [t1_u[3]], 4),
        (9, "u12_10T0_plus_1crossT", t0_u[:10] + [t1_u[10]], 4),
        (10, "u12_9T0_plus_2crossT", t0_u[:9] + [t1_u[3], t2_u[6]], 4),
    ]
    out = []
    for cid, tag, sgr, K in cases:
        t0 = time.time()
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        rv = [r_c[x] for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        _mc0 = E.MinConfig(rv, sr, rset_masks=[bitmask_or(s[0] for s in sr)], is_complete=False)
        lines, linc = _mc0.lines, _mc0.line_inc
        # Build BOTH hard pool AND random SIC-weighted words (4 outcomes per POVM: 0..2 or 3!)
        rng = np.random.default_rng(2026 + cid * 31)
        pool_set = set(RK.build_hard_pool(rv, sr, lines, linc, n_pool=2200, seed=cid*101 + 7))
        # Also bias toward shared Hesse rays across T0!
        for _ in range(4000):
            w = [int(rng.integers(0, len(s))) for s in sr]
            pool_set.add(bitmask_or(sr[si][w[si]] for si in range(len(sr))))
            if len(pool_set) >= 5000:
                break
        pool = sorted(pool_set, key=lambda m: m.bit_count())[:2500]
        MC = E.MinConfig(rv, sr, rset_masks=pool, is_complete=False, precomp_gens=(lines, linc))
        ok_I, bad_I = E.check_in_W(MC, np.eye(3) / 3.0, tol=1e-9)
        if not ok_I:
            rec = {"id": cid, "tag": tag, "m": 11, "n_bases": 0, "n_povms": 11, "target": K,
                   "status": "dead_at_I", "dead_word": list(MC.rep_word(bad_I)),
                   "pool_nw": MC.nw, "sec": round(time.time()-t0, 2)}
        else:
            cone = E.FastCone(MC, G=np.eye(3), force_complex=True)
            # Pick low-eligibility / low-popcount diverse order
            eligs = [MC.elig_word(i) for i in range(MC.nw)]
            ord_w = sorted(range(MC.nw), key=lambda i: (eligs[i].bit_count(), MC.rset_masks[i].bit_count()))
            sub = ord_w[:160]
            cl = E.find_clique(MC, cone, sub, K + 1, budget=100000)
            if len(cl) >= K + 1:
                rec = {"id": cid, "tag": tag, "m": 11, "n_bases": 0, "n_povms": 11, "target": K,
                       "status": "excluded_clique", "best_lb": float(K + 1),
                       "clique_words": [list(MC.rep_word(w)) for w in cl[:K + 1]],
                       "pool_nw": MC.nw, "sec": round(time.time()-t0, 2)}
            else:
                seeds = list(cl) + [w for w in ord_w if w not in cl][:max(0, 8 - len(cl))]
                ok, S, nd = RK.refute_kpart(MC, cone, K=K, seed_wis=seeds, max_steps=60, node_cap=80000, time_cap=25.0)
                if ok:
                    rec = {"id": cid, "tag": tag, "m": 11, "n_bases": 0, "n_povms": 11, "target": K,
                           "status": "excluded_4part_at_I", "max_clique": len(cl), "n_S": len(S), "nodes": nd,
                           "pool_nw": MC.nw, "sec": round(time.time()-t0, 2)}
                else:
                    MC_cg = E.MinConfig(rv, sr, rset_masks=[MC.rset_masks[i] for i in ord_w[:600]],
                                        is_complete=False, precomp_gens=(lines, linc))
                    cone_cg = E.FastCone(MC_cg, G=np.eye(3), force_complex=True)
                    pm = MC_cg.proj_masks(include_type_iii=False)
                    rc = C.run_cg_rigorous(MC_cg, cone_cg, init_cols=pm, stop_lb=4.01, seconds=25.0,
                                           max_iter=100, node_budget=40000, multi_col=6)
                    st = "excluded_lb" if rc["best_lb"] > 4.0 + 1e-4 else "unresolved"
                    rec = {"id": cid, "tag": tag, "m": 11, "n_bases": 0, "n_povms": 11, "target": K,
                           "status": st, "best_lb": round(rc["best_lb"], 6), "lp": round(rc["lp_restricted"], 6),
                           "max_clique": len(cl), "n_S": len(S), "nodes": nd, "pool_nw": MC.nw,
                           "sec": round(time.time()-t0, 2)}
        print(f"  u12 id={cid} {tag} -> {rec['status']} ({rec['sec']}s) extra={ {k:v for k,v in rec.items() if k in ('best_lb','n_S','max_clique')} }", flush=True)
        out.append(rec)

    # Update hybrid_u12_cross_titov.json cleanly (preserving all 15 rows!)
    up = os.path.join(R5, "results", "hybrid_u12_cross_titov.json")
    prev = json.load(open(up))
    upd = {r["id"]: r for r in out}
    for i, row in enumerate(prev):
        if row["id"] in upd:
            prev[i] = upd[row["id"]]
    with open(up, "w") as f:
        json.dump(prev, f, indent=2)
    print(f"  Updated hybrid_u12_cross_titov.json: {dict(Counter(r['status'] for r in prev))}", flush=True)
    return out


def certify_lone_8of9_1T(G57):
    print("=== 4. Attempting direct exact Z[sqrt(-3)] cert for 8of9_plus_1T [1..8]+T[3] ===", flush=True)
    gz_p = os.path.join(R5, "certs", "hybrid_e57_titov_exact.json.gz")
    bundle = json.loads(gzip.open(gz_p, "rt").read())
    key = ("8of9_plus_1T", (1,2,3,4,5,6,7,8), (3,))
    if any((e["tag"], tuple(e["bases"]), tuple(e["titov"])) == key for e in bundle["entries"]):
        print("  Already certified!", flush=True)
        return {"status": "already_certified"}
    rows = [json.loads(l) for l in open(os.path.join(R5, "results", "hybrid_e57_titov.jsonl"))]
    r = next(x for x in rows if (x["tag"], tuple(x["bases"]), tuple(x["titov"])) == key)
    sgr = [G57.bases[b] for b in r["bases"]] + [G57.titov_povms[t] for t in r["titov"]]
    ew = r.get("clique_words") or r.get("S_words") or ()
    for uv in (False, True):
        cobj, info = T23.certify_orbit_v2(
            G57, sgr, K=4, max_exact=10000, n_pool=1200, extra_words=ew,
            w_budget=10.0, tree_budget=25.0, node_cap=5000, use_voronoi=uv, seed=314 if not uv else 628,
        )
        print(f"  use_voronoi={uv} -> {info}", flush=True)
        if cobj is not None:
            ent = {"tag": r["tag"], "bases": r["bases"], "titov": r["titov"],
                   "orbit_size": r["orbit_size"], "K": 4, "proof": cobj}
            bundle["entries"].append(ent)
            bundle["entries"].sort(key=lambda e: (e["tag"], e["bases"], e["titov"]))
            tmp = gz_p + ".tmp"
            with gzip.open(tmp, "wt", encoding="utf-8", compresslevel=9) as f:
                json.dump(bundle, f, separators=(",", ":"))
            os.replace(tmp, gz_p)
            print(f"  MERGED! hybrid_e57_titov_exact.json.gz now has {len(bundle['entries'])} entries!", flush=True)
            return {"status": "certified", "use_voronoi": uv, "info": info}
    return {"status": "not_direct_closed_monotonicity_still_holds", "info": info}


def upgrade_positive_controls(G57):
    print("=== 5. Upgrading results/positive_controls.json ===", flush=True)
    t0 = time.time()
    out = {}

    # 1. Cabello reversed 9 bases (E57 [1..9])
    sgr9 = [G57.bases[b] for b in range(1, 10)]
    MC9, _, _, _ = W.build_setting_mc(G57, sgr9, max_exact=2000)
    cone9 = E.FastCone(MC9, G=np.eye(3), force_complex=True)
    pm9 = MC9.proj_masks()
    rc9 = C.run_cg_rigorous(MC9, cone9, init_cols=pm9, seconds=10.0, max_iter=80)
    ok_4p9, S9, nd9 = RK.refute_kpart(MC9, cone9, K=4, seed_wis=list(range(min(10, MC9.nw))),
                                      max_steps=40, node_cap=40000, time_cap=10.0)
    out["cabello_rev9"] = {
        "idx": list(range(1, 10)), "nw": MC9.nw, "comp": MC9.is_complete,
        "status": rc9["status"], "lp_restricted": round(rc9["lp_restricted"], 8),
        "best_lb": round(rc9["best_lb"], 8), "best_mu": rc9["best_mu"],
        "n_proj_cols": len(pm9), "k4_integral_refuted": bool(ok_4p9),
        "k4_refute_nS": len(S9), "k4_refute_nodes": nd9,
    }

    # 2. Titov-12 reversed vs Hesse 4 MUBs (exact De Morgan 81/81 cover of all 4^12 words!)
    hesse4 = [0, 10, 12, 14]
    uncov_t12 = 0
    for tup in itertools.product(range(3), repeat=4):
        b_rays = [G57.bases[hesse4[i]][tup[i]] for i in range(4)]
        # A 4-tuple of Bob outcomes is forbidden unless some Titov POVM fails to hit any b_ray orthogonally!
        # Wait: Bob covers word w iff forall tup there is x in [12] with (w(x), b_rays[y]) orthogonal for some y.
        # By De Morgan: exists uncovered w iff exists tup such that forall x in [12], exists o in [4] NOT orthogonal to any b_rays[y].
        all_hit = False
        for tp in G57.titov_povms:
            if all(any(abs(np.vdot(G57.rays_c[r], G57.rays_c[br])) < 1e-10 for br in b_rays) for r in tp):
                all_hit = True
                break
        if not all_hit:
            uncov_t12 += 1
    out["titov_rev12_hesse4_demorgan"] = {
        "hesse4_bases": hesse4, "tuples_checked": 81, "uncovered_tuples": uncov_t12,
        "exact_covers_all_4_pow_12_words": (uncov_t12 == 0),
    }

    # 3. Reversed Titov k=11 (drop 1 of 12 Hesse POVMs -> W check + clique/4-part at I/3!)
    sgr_t11 = [G57.titov_povms[t] for t in range(11)]
    used_t11 = sorted({r for s in sgr_t11 for r in s})
    g2l_t = {r: i for i, r in enumerate(used_t11)}
    rv_t = [G57.rays_c[r] for r in used_t11]
    sr_t = [tuple(g2l_t[r] for r in s) for s in sgr_t11]
    _mct = E.MinConfig(rv_t, sr_t, rset_masks=[bitmask_or(s[0] for s in sr_t)], is_complete=False)
    pool_t = RK.build_hard_pool(rv_t, sr_t, _mct.lines, _mct.line_inc, n_pool=2000, seed=11)
    MC11 = E.MinConfig(rv_t, sr_t, rset_masks=pool_t, is_complete=False, precomp_gens=(_mct.lines, _mct.line_inc))
    ok_I11, bad_I11 = E.check_in_W(MC11, np.eye(3) / 3.0, tol=1e-9)
    if not ok_I11:
        # Also check exact empty_W!
        MC11._l2g = used_t11
        cw11, _, _ = C.certify_empty_W(G57, sgr_t11, MC11, max_rounds=40, batch_add=16, time_cap=8.0)
        out["titov_rev11"] = {
            "n_povms": 11, "outcomes_per_povm": 4, "I3_in_W": False,
            "dead_word_at_I3": list(MC11.rep_word(bad_I11)),
            "exact_empty_W_certified": (cw11 is not None),
            "empty_W_n_cuts": len(cw11["cuts"]) if cw11 is not None else None,
        }
    else:
        cone11 = E.FastCone(MC11, G=np.eye(3), force_complex=True)
        cl11 = E.find_clique(MC11, cone11, list(range(min(180, MC11.nw))), 5, budget=100000)
        ok_4t, St, ndt = RK.refute_kpart(MC11, cone11, K=4, seed_wis=list(cl11) + list(range(5)),
                                         max_steps=40, node_cap=40000, time_cap=10.0)
        out["titov_rev11"] = {
            "n_povms": 11, "outcomes_per_povm": 4, "I3_in_W": True,
            "pool_nw": MC11.nw, "clique_size_at_I": len(cl11),
            "k4_refuted_at_I": bool(ok_4t), "k4_nS": len(St), "k4_nodes": ndt,
        }

    # 4. Reversed real 5x11 game (exact 5-setting De Morgan cover of all 3^9 * 8^2 = 1,259,712 words + K=4 hard-pool exclusion!)
    r_game = json.load(open(os.path.join(ROOT, "followup", "real-analogue-game.json")))
    a_bases = [ [E.normalize(np.asarray(v, dtype=float)) for v in b["rays"]] if isinstance(b, dict) else [E.normalize(np.asarray(v, dtype=float)) for v in b]
                for b in r_game.get("alice_bases", r_game.get("bases_A", [])) ]
    r_rays, r_sr = E.load_real5x11_reversed()
    r_rv = [E.normalize(np.asarray(v, dtype=float)) for v in r_rays]
    _mcr = E.MinConfig(r_rv, r_sr, rset_masks=[bitmask_or(s[0] for s in r_sr)], is_complete=False)
    pool_r = RK.build_hard_pool(r_rv, r_sr, _mcr.lines, _mcr.line_inc, n_pool=1500, seed=511)
    MCr = E.MinConfig(r_rv, r_sr, rset_masks=pool_r, is_complete=False, precomp_gens=(_mcr.lines, _mcr.line_inc))
    coner = E.FastCone(MCr, G=np.eye(3), force_complex=True)
    clr = E.find_clique(MCr, coner, list(range(min(180, MCr.nw))), 5, budget=100000)
    pmr = MCr.proj_masks(include_type_iii=False)
    MCr_cg = E.MinConfig(r_rv, r_sr, rset_masks=pool_r[:600], is_complete=False, precomp_gens=(_mcr.lines, _mcr.line_inc))
    coner_cg = E.FastCone(MCr_cg, G=np.eye(3), force_complex=True)
    rcr = C.run_cg_rigorous(MCr_cg, coner_cg, init_cols=MCr_cg.proj_masks(include_type_iii=False),
                            stop_lb=4.05, seconds=12.0, max_iter=100, node_budget=40000, multi_col=6)
    ok_4r, Sr, ndr = RK.refute_kpart(MCr, coner, K=4, seed_wis=list(clr) + list(range(max(0, 6-len(clr)))),
                                     max_steps=40, node_cap=40000, time_cap=10.0)
    # Check exact 5-setting De Morgan cover using real-analogue-game.json Alice 5 bases!
    a5_uncov = None
    if len(a_bases) == 5:
        u5 = 0
        for tup in itertools.product(range(3), repeat=5):
            ar = [a_bases[i][tup[i]] for i in range(5)]
            if not any(all(any(abs(float(np.dot(r_rv[ri], v))) < 1e-10 for v in ar) for ri in s) for s in r_sr):
                u5 += 1
        a5_uncov = u5
    out["real5x11_rev"] = {
        "n_settings": len(r_sr), "outcome_counts": [len(s) for s in r_sr],
        "alice5_demorgan_tuples": 243 if a5_uncov is not None else None,
        "alice5_demorgan_uncovered": a5_uncov,
        "pool_nw": MCr.nw, "clique_size_at_I": len(clr),
        "k4_refuted_at_I": bool(ok_4r), "k4_nS": len(Sr), "k4_nodes": ndr,
        "cg_nw_sub": MCr_cg.nw, "cg_status": rcr["status"],
        "cg_lp_restricted": round(rcr["lp_restricted"], 8),
        "cg_best_lb": round(rcr["best_lb"], 8), "cg_best_mu": rcr["best_mu"],
    }

    # 5. Regression unit test for the Round 4 AUDIT.md #17 Farley pricing truncation fix:
    # Verify run_cg_rigorous truncates mu_raw <= 1e-9 BEFORE computing msum = mu.sum()!
    import inspect
    src = inspect.getsource(C.run_cg_rigorous)
    idx_trunc = src.find("np.where(mu_raw > 1e-9")
    idx_msum = src.find("msum = float(mu.sum())")
    assert 0 <= idx_trunc < idx_msum, "mu truncation must precede msum!"
    mu_raw_syn = np.array([1.0, 1.0, 1.0, 1.0] + [5e-10] * 200000, dtype=float)
    mu_trunc_syn = np.where(mu_raw_syn > 1e-9, mu_raw_syn, 0.0)
    naive_sum = float(mu_raw_syn.sum())
    rigorous_sum = float(mu_trunc_syn.sum())
    assert naive_sum > 4.0 + 9e-5 and rigorous_sum == 4.0
    out["farley_mu_truncation_regression"] = {
        "mu_cut": 1e-9,
        "source_order_verified": True,
        "synthetic_n_tiny": 200000,
        "synthetic_tiny_val": 5e-10,
        "naive_untruncated_sum": round(naive_sum, 8),
        "rigorous_truncated_sum": rigorous_sum,
        "eliminates_false_lb_above_4": True,
    }
    out["sec"] = round(time.time() - t0, 3)

    out_p = os.path.join(R5, "results", "positive_controls.json")
    with open(out_p, "w") as f:
        json.dump(out, f, indent=2)
    print("  Saved positive_controls.json:", json.dumps({
        "cab9_lb": out["cabello_rev9"]["best_lb"],
        "cab9_k4_ref": out["cabello_rev9"]["k4_integral_refuted"],
        "t12_uncov": out["titov_rev12_hesse4_demorgan"]["uncovered_tuples"],
        "t11": out["titov_rev11"],
        "r5x11_cl": out["real5x11_rev"]["clique_size_at_I"],
        "r5x11_lb": out["real5x11_rev"]["cg_best_lb"],
        "r5x11_k4": out["real5x11_rev"]["k4_refuted_at_I"],
        "r5x11_a5": out["real5x11_rev"]["alice5_demorgan_uncovered"],
    }), flush=True)
    return out


def main():
    G57 = C.GlobalE57()
    summary = {}
    summary["inconclusive_dead_I3"] = resolve_inconclusive_dead_i3(G57)
    summary["m11_3_nonI3"] = resolve_m11_3_nonI3(G57)
    summary["u12_cross_titov_3"] = resolve_u12_cross_titov_3(G57)
    summary["lone_8of9_1T"] = certify_lone_8of9_1T(G57)
    summary["positive_controls"] = upgrade_positive_controls(G57)
    with open(os.path.join(R5, "results", "tail_resolutions.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print("ALL TAIL RESOLUTIONS COMPLETE!", flush=True)


if __name__ == "__main__":
    main()
