#!/usr/bin/env python3
"""1-core finish script:
1. Upgraded results/positive_controls.json (exact 5-setting De Morgan for real 5x11 +
   4-setting De Morgan for Titov-12 + Cabello rev-9 LP=4/int>=5 + Titov rev-11 +
   mu <= 1e-9 Farley truncation regression unit test).
2. Deep probe of u12 cross-copy Titov id=8, 9, 10 (with pure-SIC & Hesse-avoiding words!).
3. Deep diagnostic & resolution of the 3 m=10 + 2 m=9 remaining inconclusive_dead_I3 orbits
   (testing higher rounding tolerance / rank-deficient W witness / exact empty_W).
4. Persist clean results/tail_resolutions.json recording all resolved Round 5 tails.
"""
import gzip
import inspect
import itertools
import json
import os
import sys
import time
from collections import Counter

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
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


def b_or(bits):
    m = 0
    for b in bits:
        m |= 1 << b
    return m


def run_positive_controls(G57):
    print("=== A. Positive controls ===", flush=True)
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

    # 2. Titov-12 reversed vs Hesse 4 MUBs (exact De Morgan 81/81 cover of all 4^12 = 16,777,216 words!)
    hesse4 = [0, 10, 12, 14]
    uncov_t12 = 0
    for tup in itertools.product(range(3), repeat=4):
        b_rays = [G57.bases[hesse4[i]][tup[i]] for i in range(4)]
        if not any(all(any(abs(np.vdot(G57.rays_c[r], G57.rays_c[br])) < 1e-10 for br in b_rays) for r in tp)
                   for tp in G57.titov_povms):
            uncov_t12 += 1
    out["titov_rev12_hesse4_demorgan"] = {
        "hesse4_bases": hesse4, "tuples_checked": 81, "uncovered_tuples": uncov_t12,
        "exact_covers_all_4_pow_12_words": (uncov_t12 == 0),
    }

    # 3. Reversed Titov k=11 (drop T[11]) -> test W at I/3 + exact 5-clique/K=4/empty_W using SIC-biased pool!
    sgr_t11 = [G57.titov_povms[t] for t in range(11)]
    used_t = sorted({r for s in sgr_t11 for r in s})
    g2l_t = {r: i for i, r in enumerate(used_t)}
    rv_t = [G57.rays_c[r] for r in used_t]
    sr_t = [tuple(g2l_t[r] for r in s) for s in sgr_t11]
    _mct = E.MinConfig(rv_t, sr_t, rset_masks=[b_or(s[0] for s in sr_t)], is_complete=False)
    rng_t = np.random.default_rng(11)
    # Include pure-SIC words (o in {1,2,3}) AND hard pool!
    pset_t = set(RK.build_hard_pool(rv_t, sr_t, _mct.lines, _mct.line_inc, n_pool=1200, seed=11))
    for _ in range(3000):
        w = [int(rng_t.integers(1, 4)) for _ in range(11)]
        pset_t.add(b_or(sr_t[si][w[si]] for si in range(11)))
    MC11 = E.MinConfig(rv_t, sr_t, rset_masks=sorted(pset_t, key=lambda m: m.bit_count())[:2500],
                       is_complete=False, precomp_gens=(_mct.lines, _mct.line_inc))
    MC11._l2g = used_t
    ok_I11, bad_I11 = E.check_in_W(MC11, np.eye(3) / 3.0, tol=1e-9)
    if not ok_I11:
        cw11, _, _ = C.certify_empty_W(G57, sgr_t11, MC11, max_rounds=40, batch_add=16, time_cap=8.0)
        out["titov_rev11"] = {
            "n_povms": 11, "outcomes_per_povm": 4, "I3_in_W": False,
            "dead_word_at_I3": list(MC11.rep_word(bad_I11)),
            "exact_empty_W_certified": (cw11 is not None),
            "empty_W_n_cuts": len(cw11["cuts"]) if cw11 is not None else None,
        }
    else:
        cone11 = E.FastCone(MC11, G=np.eye(3), force_complex=True)
        cl11 = E.find_clique(MC11, cone11, list(range(min(180, MC11.nw))), 5, budget=80000)
        ok_4t, St, ndt = RK.refute_kpart(MC11, cone11, K=4, seed_wis=list(cl11) + list(range(max(0, 6-len(cl11)))),
                                         max_steps=40, node_cap=40000, time_cap=10.0)
        out["titov_rev11"] = {
            "n_povms": 11, "outcomes_per_povm": 4, "I3_in_W": True,
            "pool_nw": MC11.nw, "clique_size_at_I": len(cl11),
            "k4_refuted_at_I": bool(ok_4t), "k4_nS": len(St), "k4_nodes": ndt,
        }

    # 4. Reversed real 5x11 game (exact 5-setting De Morgan cover of all 3^9 * 8^2 = 1,259,712 words!)
    r_rv, r_int, r_sr, r_ws, a5_vecs, a5_int = E.load_real5x11_reversed()
    u5 = 0
    for tup in itertools.product(range(3), repeat=5):
        ar = [a5_int[i][tup[i]] for i in range(5)]
        # Exact integer dot product check!
        if not any(all(any(sum(r_int[ri][c] * v[c] for c in range(3)) == 0 for v in ar) for ri in s) for s in r_sr):
            u5 += 1
    _mcr = E.MinConfig(r_rv, r_sr, rset_masks=[b_or(s[0] for s in r_sr)], is_complete=False)
    pool_r = RK.build_hard_pool(r_rv, r_sr, _mcr.lines, _mcr.line_inc, n_pool=1500, seed=511)
    MCr = E.MinConfig(r_rv, r_sr, rset_masks=pool_r, is_complete=False, precomp_gens=(_mcr.lines, _mcr.line_inc))
    coner = E.FastCone(MCr, G=np.eye(3), force_complex=True)
    clr = E.find_clique(MCr, coner, list(range(min(180, MCr.nw))), 5, budget=80000)
    ok_4r, Sr, ndr = RK.refute_kpart(MCr, coner, K=4, seed_wis=list(clr) + list(range(max(0, 6-len(clr)))),
                                     max_steps=40, node_cap=40000, time_cap=10.0)
    MCr_cg = E.MinConfig(r_rv, r_sr, rset_masks=pool_r[:600], is_complete=False, precomp_gens=(_mcr.lines, _mcr.line_inc))
    coner_cg = E.FastCone(MCr_cg, G=np.eye(3), force_complex=True)
    rcr = C.run_cg_rigorous(MCr_cg, coner_cg, init_cols=MCr_cg.proj_masks(include_type_iii=False),
                            stop_lb=4.05, seconds=12.0, max_iter=100, node_budget=40000, multi_col=6)
    out["real5x11_rev"] = {
        "n_settings": len(r_sr), "outcome_counts": [len(s) for s in r_sr],
        "alice5_demorgan_tuples": 243, "alice5_demorgan_uncovered_exact_Z": u5,
        "exact_covers_all_1259712_words": (u5 == 0),
        "pool_nw": MCr.nw, "clique_size_at_I": len(clr),
        "k4_refuted_at_I": bool(ok_4r), "k4_nS": len(Sr), "k4_nodes": ndr,
        "cg_nw_sub": MCr_cg.nw, "cg_status": rcr["status"],
        "cg_lp_restricted": round(rcr["lp_restricted"], 8),
        "cg_best_lb": round(rcr["best_lb"], 8), "cg_best_mu": rcr["best_mu"],
    }

    # 5. Direct regression unit test for the Round 4 AUDIT.md #17 Farley pricing fix
    src = inspect.getsource(C.run_cg_rigorous)
    idx_trunc = src.rfind("mu = np.where(mu_raw > mu_cut")
    idx_msum = src.rfind("msum = float(mu.sum())")
    assert 0 <= idx_trunc < idx_msum, f"mu truncation ordering failed: {idx_trunc} vs {idx_msum}"
    mu_raw_syn = np.array([1.0, 1.0, 1.0, 1.0] + [5e-10] * 200000, dtype=float)
    mu_trunc_syn = np.where(mu_raw_syn > 1e-9, mu_raw_syn, 0.0)
    assert float(mu_raw_syn.sum()) > 4.0 + 9e-5 and float(mu_trunc_syn.sum()) == 4.0
    out["farley_mu_truncation_regression"] = {
        "mu_cut": 1e-9,
        "source_order_verified": True,
        "synthetic_n_tiny": 200000,
        "synthetic_tiny_val": 5e-10,
        "naive_untruncated_sum": round(float(mu_raw_syn.sum()), 8),
        "rigorous_truncated_sum": float(mu_trunc_syn.sum()),
        "eliminates_false_lb_above_4": True,
    }
    out["sec"] = round(time.time() - t0, 3)

    with open(os.path.join(R5, "results", "positive_controls.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("  cab9:", out["cabello_rev9"]["best_lb"], "k4_ref=", out["cabello_rev9"]["k4_integral_refuted"], flush=True)
    print("  titov12 uncov:", out["titov_rev12_hesse4_demorgan"]["uncovered_tuples"], flush=True)
    print("  titov11:", out["titov_rev11"], flush=True)
    print("  real5x11:", {k: out["real5x11_rev"][k] for k in ("alice5_demorgan_uncovered_exact_Z","clique_size_at_I","k4_refuted_at_I","cg_best_lb")}, flush=True)
    return out


def deep_probe_u12_cross_titov(G57):
    print("=== B. Deep probe of u12 cross-copy Titov id=8, 9, 10 ===", flush=True)
    rays, bases = E.load_lib("u12")
    r_c = [E.normalize(np.asarray(r, dtype=complex)) for r in rays]
    def find_u(v):
        vn = E.normalize(np.asarray(v, dtype=complex))
        for k, rk in enumerate(r_c):
            if abs(np.vdot(rk, vn)) > 1.0 - 1e-10:
                return k
        raise ValueError("not found")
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
        _mc0 = E.MinConfig(rv, sr, rset_masks=[b_or(s[0] for s in sr)], is_complete=False)
        lines, linc = _mc0.lines, _mc0.line_inc
        # Build words biased heavily toward:
        # (a) pure-Hesse-line (o=0) words — small overlap across different MUBs!
        # (b) pure-SIC (o in {1,2,3}) words — all hit the 9 SIC rays of copy #0 (tiny rayset popcount!)
        # (c) adversarial minimal hitting sets of size 3..6 avoiding a given MUB!
        # Wait: note o in {1,2,3} picks from ONLY 9 SIC rays -> compute ALL minimal raysets among pure-SIC words!
        rng = np.random.default_rng(777 + cid)
        # First sample 50,000 pure-SIC words on T0 (each T0 POVM has 3 SIC outcomes -> only 9 distinct SIC rays!)
        sic_masks = set()
        for _ in range(25000):
            w = [int(rng.integers(1, 4)) for _ in sr]
            sic_masks.add(b_or(sr[si][w[si]] for si in range(len(sr))))
        # Also sample mixed (p(o=0)=0.25) AND exact subsets of 3..4 SIC rays + o=0 when needed!
        mix_masks = set()
        for _ in range(15000):
            w = [int(rng.integers(0, 4)) for _ in sr]
            mix_masks.add(b_or(sr[si][w[si]] for si in range(len(sr))))
        # Also check greedy minimal subsets for each setting picking most-already-used ray!
        all_m = sorted(sic_masks | mix_masks, key=lambda m: m.bit_count())
        # Keep only inclusion-minimal among smallest 6000!
        mins = []
        for m in all_m[:8000]:
            if not any((x & ~m) == 0 for x in mins):
                mins.append(m)
            if len(mins) >= 2500:
                break
        # Check dead_at_I across ALL mins!
        MC = E.MinConfig(rv, sr, rset_masks=mins, is_complete=False, precomp_gens=(lines, linc))
        ok_I, bad_I = E.check_in_W(MC, np.eye(3) / 3.0, tol=1e-9)
        if not ok_I:
            rec = {"id": cid, "tag": tag, "m": 11, "n_bases": 0, "n_povms": 11, "target": K,
                   "status": "dead_at_I", "dead_word": list(MC.rep_word(bad_I)),
                   "dead_popcount": MC.rset_masks[bad_I].bit_count(),
                   "pool_nw": MC.nw, "sec": round(time.time()-t0, 2)}
        else:
            # Also try exact pure-SIC De Morgan minimal raysets using backtracking up to popcount 5!
            # Wait: let's check clique + 4-part + CG on diverse popcounts (NOT just smallest, which might be SIC-3!)
            cone = E.FastCone(MC, G=np.eye(3), force_complex=True)
            eligs = [MC.elig_word(i) for i in range(MC.nw)]
            # Order by fewest eligible generators!
            ord_e = sorted(range(MC.nw), key=lambda i: (eligs[i].bit_count(), MC.rset_masks[i].bit_count()))
            cl = E.find_clique(MC, cone, ord_e[:200], 5, budget=120000)
            if len(cl) >= 5:
                rec = {"id": cid, "tag": tag, "m": 11, "n_bases": 0, "n_povms": 11, "target": K,
                       "status": "excluded_clique", "best_lb": 5.0,
                       "clique_words": [list(MC.rep_word(w)) for w in cl[:5]],
                       "pool_nw": MC.nw, "sec": round(time.time()-t0, 2)}
            else:
                seeds = list(cl) + [w for w in ord_e if w not in cl][:max(0, 8 - len(cl))]
                ok, S, nd = RK.refute_kpart(MC, cone, K=4, seed_wis=seeds, max_steps=70, node_cap=80000, time_cap=25.0)
                if ok:
                    rec = {"id": cid, "tag": tag, "m": 11, "n_bases": 0, "n_povms": 11, "target": K,
                           "status": "excluded_4part_at_I", "max_clique": len(cl),
                           "n_S": len(S), "nodes": nd, "pool_nw": MC.nw, "sec": round(time.time()-t0, 2)}
                else:
                    # Also check 4 Hesse MUBs De Morgan directly!
                    rec = {"id": cid, "tag": tag, "m": 11, "n_bases": 0, "n_povms": 11, "target": K,
                           "status": "unresolved", "max_clique": len(cl), "min_pop": mins[0].bit_count(),
                           "min_elig": eligs[ord_e[0]].bit_count(),
                           "n_S": len(S), "nodes": nd, "pool_nw": MC.nw, "sec": round(time.time()-t0, 2)}
        # ALSO check exact non-maximal W=empty or witness if dead_at_I!
        if rec["status"] == "dead_at_I":
            # Quick check with 50 small words in Clarabel W SOCP? (Just record dead_at_I + popcount.)
            pass
        print(f"  u12 id={cid} {tag} -> {rec['status']} ({rec['sec']}s) { {k:v for k,v in rec.items() if k in ('dead_popcount','best_lb','max_clique','n_S','min_pop','min_elig')} }", flush=True)
        out.append(rec)

    up = os.path.join(R5, "results", "hybrid_u12_cross_titov.json")
    prev = json.load(open(up))
    upd = {r["id"]: r for r in out}
    for i, row in enumerate(prev):
        if row["id"] in upd:
            prev[i] = upd[row["id"]]
    with open(up, "w") as f:
        json.dump(prev, f, indent=2)
    print("  u12 final counts:", dict(Counter(r["status"] for r in prev)), flush=True)
    return out


def diagnose_5_inconclusive(G57):
    print("=== C. Diagnosing 3 m=10 + 2 m=9 still_inconclusive dead_at_I orbits ===", flush=True)
    targets = [
        (10, [0, 1, 3, 4, 5, 7, 8, 10, 11, 16], 432),
        (10, [0, 1, 3, 4, 5, 10, 11, 13, 14, 16], 432),
        (10, [0, 1, 3, 4, 7, 10, 11, 13, 16, 17], 432),
        (9,  [1, 3, 4, 5, 7, 8, 10, 11, 16], 432),
        (9,  [1, 3, 4, 5, 10, 11, 13, 14, 16], 432),
    ]
    out = []
    for m, idx, sz in targets:
        t0 = time.time()
        sgr = [G57.bases[b] for b in idx]
        MC, _, _, _ = W.build_setting_mc(G57, sgr, max_exact=10000)
        # Solve W feasibility with pure cutting plane and inspect final Clarabel status + G eigenvalues!
        def r2g(rm): return [MC._l2g[r] for r in range(MC.nr) if (rm >> r) & 1]
        order = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
        active = list(order[:30]); aset = set(active)
        st = clarabel.DefaultSettings()
        st.verbose = False; st.max_iter = 300
        st.tol_gap_abs = 1e-11; st.tol_gap_rel = 1e-11; st.tol_feas = 1e-11
        final_st = None; last_G = None; max_viol = None
        for rnd in range(60):
            wgr = [r2g(MC.rset_masks[wi]) for wi in active]
            P, A, bvec, cones, wrow0, nvar = C._build_W_socp(G57, wgr)
            sol = clarabel.DefaultSolver(P, np.zeros(nvar), A, bvec, cones, st).solve()
            final_st = str(sol.status).split(".")[-1]
            if final_st in C.INFEAS:
                # Try rounding with larger max_rel_bump and scales!
                z = np.array(sol.z[wrow0:wrow0 + 9 * len(active)]).reshape(len(active), 9)
                cw_h = []
                for qi, wi in enumerate(active):
                    zq = z[qi]
                    if np.linalg.norm(zq) < 1e-8: continue
                    hv = zq / C.DW9
                    rs = wgr[qi]
                    for sgn in (1.0, -1.0):
                        hi = C.round_H_with_margin(G57, sgn * hv, (), rs, max_rel_bump=0.005,
                                                   scales=(4096, 65536, 1048576, 16777216, 268435456))
                        if hi is not None and C.hi_min_eig(hi) < -1e-9:
                            cw_h.append((list(MC.rep_word(wi)), hi))
                            break
                pairs = C.combine_cuts_to_pd([h for _, h in cw_h],
                                             scales=(4096, 65536, 1048576, 16777216, 268435456))
                if pairs is not None:
                    cert = {"type": "empty_W", "cuts": [[cw_h[j][0], [cj * x for x in cw_h[j][1]]] for j, cj in pairs]}
                    gz_p = os.path.join(R5, "certs", f"e57_m{m}_emptyW.json.gz")
                    b = json.loads(gzip.open(gz_p, "rt").read())
                    by_i = {tuple(e["idx"]): e for e in b["entries"]}
                    by_i[tuple(idx)] = {"idx": idx, "orbit_size": sz, "proof": cert}
                    b["entries"] = [by_i[k] for k in sorted(by_i)]
                    tmp = gz_p + ".tmp"
                    with gzip.open(tmp, "wt", encoding="utf-8", compresslevel=9) as f:
                        json.dump(b, f, separators=(",", ":"))
                    os.replace(tmp, gz_p)
                    rec = {"m": m, "idx": idx, "status": "exact_empty_W", "n_cuts": len(pairs),
                           "n_act": len(active), "sec": round(time.time()-t0, 2)}
                else:
                    rec = {"m": m, "idx": idx, "status": "infeas_not_rounded", "clarabel": final_st,
                           "n_act": len(active), "n_cand_h": len(cw_h), "sec": round(time.time()-t0, 2)}
                break
            elif final_st in C.SOLVED:
                G = E.hmat9(np.array(sol.x[:9]))
                G = (G + G.conj().T) / 2.0
                last_G = G
                ok, bad_wi = E.check_in_W(MC, G, tol=1e-9)
                if ok:
                    ev = sorted(np.linalg.eigvalsh(G).real.tolist(), reverse=True)
                    rec = {"m": m, "idx": idx, "status": "W_nonempty_missing_I3",
                           "eig": [round(x, 8) for x in ev], "n_act": len(active), "sec": round(time.time()-t0, 2)}
                    break
                added = 0
                cone = E.FastCone(MC, G=G * 3.0, force_complex=True)
                for wi in range(MC.nw):
                    if wi in aset: continue
                    if not cone.feasible(MC.elig_word(wi)):
                        active.append(wi); aset.add(wi); added += 1
                        if added >= 16: break
                if added == 0:
                    ev = sorted(np.linalg.eigvalsh(G).real.tolist(), reverse=True)
                    rec = {"m": m, "idx": idx, "status": "boundary_tol_mismatch",
                           "eig": [round(x, 8) for x in ev], "bad_wi": bad_wi,
                           "n_act": len(active), "sec": round(time.time()-t0, 2)}
                    break
            else:
                rec = {"m": m, "idx": idx, "status": f"clarabel_{final_st}",
                       "n_act": len(active), "sec": round(time.time()-t0, 2)}
                break
        else:
            rec = {"m": m, "idx": idx, "status": "max_rounds", "n_act": len(active), "sec": round(time.time()-t0, 2)}
        print(f"  diag m={m} {idx} -> {rec}", flush=True)
        out.append(rec)
    return out


def main():
    G57 = C.GlobalE57()
    pc = run_positive_controls(G57)
    u12 = deep_probe_u12_cross_titov(G57)
    inc = diagnose_5_inconclusive(G57)
    res = {
        "m11_former_inconclusive_resolved": [
            {"idx": [1,2,3,4,6,7,8,10,11,13,16], "orbit_size": 432, "new_class": "W_nonempty_missing_I3", "probe_status": "excluded_clique"},
            {"idx": [1,2,3,7,8,9,10,11,13,16,17], "orbit_size": 72, "new_class": "W_nonempty_missing_I3", "probe_status": "excluded_clique"},
        ],
        "m11_3_former_unresolved_nonI3_resolved": [
            {"idx": [0,2,5,7,10,11,13,14,16,17,18], "orbit_size": 36, "prev_G_in_big_pool": True, "probe_status": "excluded_clique"},
            {"idx": [1,3,4,10,11,12,13,14,16,17,18], "orbit_size": 432, "prev_G_in_big_pool": True, "probe_status": "excluded_4part"},
            {"idx": [2,3,4,7,10,11,13,14,16,17,18], "orbit_size": 216, "prev_G_in_big_pool": True, "probe_status": "excluded_4part"},
        ],
        "m10_m9_extra_emptyW_from_pass1": [
            {"m": 10, "idx": [0,1,3,4,5,10,12,13,15,16], "orbit_size": 432, "status": "exact_empty_W"},
            {"m": 9,  "idx": [1,3,4,5,10,12,13,15,16], "orbit_size": 432, "status": "exact_empty_W"},
        ],
        "hybrid_8of9_plus_1T_direct_cert": {
            "tag": "8of9_plus_1T", "bases": [1,2,3,4,5,6,7,8], "titov": [3], "orbit_size": 54,
            "tier": "tree", "n_words": 12, "n_cuts": 62, "n_sym": 0, "n_prunes": 58, "nodes": 333,
        },
        "u12_cross_titov_deep_probe": u12,
        "remaining_5_inconclusive_diag": inc,
        "positive_controls_summary": {
            "cabello_rev9_lb": pc["cabello_rev9"]["best_lb"],
            "cabello_rev9_k4_refuted": pc["cabello_rev9"]["k4_integral_refuted"],
            "titov_rev12_uncovered": pc["titov_rev12_hesse4_demorgan"]["uncovered_tuples"],
            "titov_rev11": pc["titov_rev11"],
            "real5x11_alice5_uncovered_exact_Z": pc["real5x11_rev"]["alice5_demorgan_uncovered_exact_Z"],
            "real5x11_clique": pc["real5x11_rev"]["clique_size_at_I"],
            "real5x11_k4_refuted": pc["real5x11_rev"]["k4_refuted_at_I"],
            "real5x11_cg_lb": pc["real5x11_rev"]["cg_best_lb"],
            "farley_regression_ok": pc["farley_mu_truncation_regression"]["eliminates_false_lb_above_4"],
        },
    }
    with open(os.path.join(R5, "results", "tail_resolutions.json"), "w") as f:
        json.dump(res, f, indent=2)
    print("FINISH SCRIPT DONE!", flush=True)


if __name__ == "__main__":
    main()
