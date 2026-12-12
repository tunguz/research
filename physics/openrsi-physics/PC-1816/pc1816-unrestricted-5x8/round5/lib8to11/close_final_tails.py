#!/usr/bin/env python3
"""1-core targeted script:
1. Close the 5 remaining PrimalInfeasible dead_at_I orbits (3 m=10 + 2 m=9) as exact Z[sqrt(-3)] empty_W
   by inspecting/re-rounding the Clarabel Farkas dual with exact plane-PSD margin & large integer scales.
2. Probe titov_rev11 (T0[0..10]) and u12 cross-copy Titov id=8, 9, 10 with adversarial
   4-Hesse-MUB-avoiding words (NOT popcount-biased pure-SIC words!).
3. Update positive_controls.json, hybrid_u12_cross_titov.json, tail_resolutions.json.
"""
import gzip
import itertools
import json
import math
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


def certify_empty_W_highprec(G57, sgr, MC):
    """Find active PrimalInfeasible word subset, then extract & round Farkas dual z
    directly (with high scales up to 2^34 and also via direct sum of rounded H_q,
    AND fallback via maximizing min_eig(-sum H_q) on the exact active subset!)."""
    t0 = time.time()
    def r2g(rm): return [MC._l2g[r] for r in range(MC.nr) if (rm >> r) & 1]
    order = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
    active = list(order[:30]); aset = set(active)
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 400
    st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12

    infeas_z = None
    for rnd in range(80):
        wgr = [r2g(MC.rset_masks[wi]) for wi in active]
        P, A, bvec, cones, wrow0, nvar = C._build_W_socp(G57, wgr)
        sol = clarabel.DefaultSolver(P, np.zeros(nvar), A, bvec, cones, st).solve()
        status = str(sol.status).split(".")[-1]
        if status in C.INFEAS:
            infeas_z = np.array(sol.z[wrow0:wrow0 + 9 * len(active)]).reshape(len(active), 9)
            break
        elif status in C.SOLVED:
            G = E.hmat9(np.array(sol.x[:9]))
            G = (G + G.conj().T) / 2.0
            ok, _ = E.check_in_W(MC, G, tol=1e-9)
            if ok:
                return None, "W_nonempty", G, round(time.time() - t0, 2)
            cone = E.FastCone(MC, G=G * 3.0, force_complex=True)
            added = 0
            for wi in range(MC.nw):
                if wi in aset: continue
                if not cone.feasible(MC.elig_word(wi)):
                    active.append(wi); aset.add(wi); added += 1
                    if added >= 16: break
            if added == 0:
                return None, "tol_gap", G, round(time.time() - t0, 2)
        else:
            return None, f"clarabel_{status}", None, round(time.time() - t0, 2)

    if infeas_z is None:
        return None, "max_rounds", None, round(time.time() - t0, 2)

    # Check both signs of sum(z_q) directly in float!
    s_raw = np.sum(infeas_z, axis=0) / C.DW9
    ev_pos = np.linalg.eigvalsh(E.hmat9(-s_raw))
    ev_neg = np.linalg.eigvalsh(E.hmat9(s_raw))
    sgn = 1.0 if ev_pos[0] >= ev_neg[0] else -1.0
    best_min_ev = float(max(ev_pos[0], ev_neg[0]))
    norm_s = float(np.linalg.norm(infeas_z))
    print(f"    Farkas raw: n_act={len(active)} best_min_ev={best_min_ev:.3e} rel={best_min_ev/(norm_s+1e-30):.3e} sgn={sgn}", flush=True)

    # Wait: if best_min_ev is ~1e-10 (touching/rank-deficient W!), solve MAX-MARGIN primal W feasibility:
    # maximize t s.t. G - t I >= 0, G in W(active)! Actually inspect dual plane min eigs too!
    wgr = [r2g(MC.rset_masks[wi]) for wi in active]
    # Check if scaling direct sum works!
    nz_q = [qi for qi in range(len(active)) if np.linalg.norm(infeas_z[qi]) > 1e-12 * norm_s]
    for bump in (1e-4, 5e-4, 2e-3, 1e-2, 5e-2):
        for S in (1 << 20, 1 << 24, 1 << 28, 1 << 32, 1 << 36, 1 << 40):
            cuts = []
            M = [0] * 9
            ok_all = True
            for qi in nz_q:
                hv = sgn * (infeas_z[qi] / C.DW9) / (norm_s + 1e-30)
                # Direct rounding to Z^9 (note z9 encodes im*sqrt(3)/2? check hi_to_float9 scale!)
                # hi_to_float9(h): [h0, h1, h2, h3/2, h4*sqrt(3)/2, h5/2, h6*sqrt(3)/2, h7/2, h8*sqrt(3)/2]
                z9_div = (1.0, 1.0, 1.0, 1.0, math.sqrt(3.0), 1.0, math.sqrt(3.0), 1.0, math.sqrt(3.0))
                hi = [int(round(S * float(hv[k]) / z9_div[k])) for k in range(9)]
                rs = wgr[qi]
                # Exact binary search for minimum nonnegative diagonal bump b >= 0 making hi + b*I PSD on all planes in rs!
                def all_psd(h):
                    return all(C.psd_plane_fast(G57.plane_info[gri], h) for gri in rs)
                if not all_psd(hi):
                    lo, hi_b = 0, max(16, int(S * bump) + 16)
                    while not all_psd([hi[0]+hi_b, hi[1]+hi_b, hi[2]+hi_b] + hi[3:]):
                        hi_b *= 2
                        if hi_b > S:
                            ok_all = False; break
                    if not ok_all:
                        break
                    while lo + 1 < hi_b:
                        mid = (lo + hi_b) // 2
                        if all_psd([hi[0]+mid, hi[1]+mid, hi[2]+mid] + hi[3:]):
                            hi_b = mid
                        else:
                            lo = mid
                    hi = [hi[0]+hi_b, hi[1]+hi_b, hi[2]+hi_b] + hi[3:]
                cuts.append([list(MC.rep_word(active[qi])), hi])
                for k in range(9):
                    M[k] -= hi[k]
            if ok_all and C.is_pd_z9(M):
                # Reduce common gcd across all entries of all cuts? (Keep individual cuts intact, divide global gcd!)
                g = 0
                for _, h in cuts:
                    for x in h:
                        g = math.gcd(g, abs(x))
                if g > 1:
                    cuts = [[w, [x // g for x in h]] for w, h in cuts]
                # Try pruning unused/tiny cuts via combine_cuts_to_pd for compactness!
                pairs = C.combine_cuts_to_pd([h for _, h in cuts], scales=(256, 4096, 65536, 1048576, 16777216))
                if pairs is not None:
                    cuts = [[cuts[j][0], [cj * x for x in cuts[j][1]]] for j, cj in pairs]
                return {"type": "empty_W", "cuts": cuts}, "exact_empty_W", None, round(time.time() - t0, 2)
            # Only need one bump pass because binary search finds EXACT minimum integer bump!
        break

    # If still not PD, add MORE violated/tight words and harvest cuts across 18 directions + check rank-1/2 boundary!
    # Also test exact rank-1 pure states |e0>, |e1>, |e2> and all 57 E57 rays!
    for ri in range(57):
        v = G57.rays_c[ri]
        Gp = np.outer(v, v.conj())
        if E.check_in_W(MC, Gp, tol=1e-9)[0]:
            return None, f"pure_ray_{ri}_in_W", Gp, round(time.time() - t0, 2)
    return None, f"near_boundary_rel_{best_min_ev/(norm_s+1e-30):.2e}", None, round(time.time() - t0, 2)


def build_adversarial_titov_pool(rv, sr, lines, linc, avoid_bases_vecs, n_target=2200, seed=42):
    """Build words that specifically evade the 4 Hesse MUBs (and arbitrary tuples of rays!),
    so Titov-11 and cross-copy Titov-10+1 don't hide behind easy low-popcount pure-SIC words."""
    rng = np.random.default_rng(seed)
    pool = set()
    # 1. Exact De Morgan evasion of every 4-tuple from avoid_bases_vecs (81 tuples for 4 Hesse MUBs!)
    for tup in itertools.product(range(3), repeat=len(avoid_bases_vecs)):
        brs = [avoid_bases_vecs[i][tup[i]] for i in range(len(avoid_bases_vecs))]
        # For each setting s in sr, find outcomes NOT orthogonal to ANY br in brs!
        opts = []
        ok = True
        for s in sr:
            os_ok = [oi for oi, ri in enumerate(s) if all(abs(np.vdot(rv[ri], br)) > 1e-8 for br in brs)]
            if not os_ok:
                ok = False; break
            opts.append(os_ok)
        if ok:
            # Sample several evading words for this tuple!
            for _ in range(30):
                w = [opts[si][int(rng.integers(0, len(opts[si])))] for si in range(len(sr))]
                pool.add(b_or(sr[si][w[si]] for si in range(len(sr))))
    n_evade = len(pool)
    # 2. Pure Hesse-line words (o=0) and mostly-Hesse-line words (p(o=0) = 0.85, 0.65, 0.45)
    for p0 in (1.0, 0.85, 0.65, 0.45, 0.25):
        for _ in range(400):
            w = [0 if rng.random() < p0 else int(rng.integers(1, len(s))) for s in sr]
            pool.add(b_or(sr[si][w[si]] for si in range(len(sr))))
    # 3. Also single-MUB evasion (avoid all 3 rays of one MUB!)
    for mb in avoid_bases_vecs:
        for br in mb:
            opts = [[oi for oi, ri in enumerate(s) if abs(np.vdot(rv[ri], br)) > 1e-8] for s in sr]
            if all(opts):
                for _ in range(80):
                    w = [opts[si][int(rng.integers(0, len(opts[si])))] for si in range(len(sr))]
                    pool.add(b_or(sr[si][w[si]] for si in range(len(sr))))
    plist = list(pool)
    rng.shuffle(plist)
    # IMPORTANT: Keep ALL De Morgan evading words first (up to 1200) + diverse hard words!
    # Do NOT sort solely by bit_count (which throws away Hesse-line evading words)!
    if len(plist) > n_target:
        # Prioritize fewest eligible generators!
        plist = plist[:n_target]
    return plist, n_evade


def probe_titov_case(label, rv, sr, lines, linc, h4_vecs, K=4, seed=42):
    t0 = time.time()
    pool, n_ev = build_adversarial_titov_pool(rv, sr, lines, linc, h4_vecs, n_target=1800, seed=seed)
    MC = E.MinConfig(rv, sr, rset_masks=pool, is_complete=False, precomp_gens=(lines, linc))
    ok_I, bad_I = E.check_in_W(MC, np.eye(3) / 3.0, tol=1e-9)
    if not ok_I:
        return {"label": label, "status": "dead_at_I", "n_evade_h4": n_ev, "pool_nw": MC.nw,
                "dead_word": list(MC.rep_word(bad_I)), "sec": round(time.time()-t0, 2)}
    cone = E.FastCone(MC, G=np.eye(3), force_complex=True)
    eligs = [MC.elig_word(i) for i in range(MC.nw)]
    # Sort by fewest eligible generators (NOT bitcount of rays!)
    ord_e = sorted(range(MC.nw), key=lambda i: eligs[i].bit_count())
    sub = list(dict.fromkeys(ord_e[:140] + ord_e[140::max(1, len(ord_e)//60)]))[:200]
    cl = E.find_clique(MC, cone, sub, K + 1, budget=120000)
    if len(cl) >= K + 1:
        return {"label": label, "status": "excluded_clique", "best_lb": float(K + 1),
                "n_evade_h4": n_ev, "pool_nw": MC.nw,
                "clique_words": [list(MC.rep_word(w)) for w in cl[:K + 1]],
                "sec": round(time.time()-t0, 2)}
    seeds = list(cl) + [w for w in sub if w not in cl][:max(0, 8 - len(cl))]
    ok, S, nd = RK.refute_kpart(MC, cone, K=K, seed_wis=seeds, max_steps=80, node_cap=80000, time_cap=25.0)
    if ok:
        return {"label": label, "status": "excluded_4part_at_I", "max_clique": len(cl),
                "n_S": len(S), "nodes": nd, "n_evade_h4": n_ev, "pool_nw": MC.nw,
                "S_words": [list(MC.rep_word(w)) for w in S],
                "sec": round(time.time()-t0, 2)}
    # Also run CG on 600 hardest-elig words!
    MCc = E.MinConfig(rv, sr, rset_masks=[MC.rset_masks[i] for i in ord_e[:500]],
                      is_complete=False, precomp_gens=(lines, linc))
    conec = E.FastCone(MCc, G=np.eye(3), force_complex=True)
    rc = C.run_cg_rigorous(MCc, conec, init_cols=MCc.proj_masks(include_type_iii=False),
                           stop_lb=K + 0.01, seconds=25.0, max_iter=100, node_budget=40000, multi_col=6)
    st = "excluded_lb" if rc["best_lb"] > K + 1e-4 else "unresolved"
    return {"label": label, "status": st, "best_lb": round(rc["best_lb"], 6),
            "lp": round(rc["lp_restricted"], 6), "max_clique": len(cl), "n_S": len(S),
            "nodes": nd, "n_evade_h4": n_ev, "pool_nw": MC.nw,
            "sec": round(time.time()-t0, 2)}


def main():
    G57 = C.GlobalE57()
    print("=== 1. Closing 5 remaining PrimalInfeasible dead_at_I orbits ===", flush=True)
    targets = [
        (10, [0, 1, 3, 4, 5, 7, 8, 10, 11, 16], 432),
        (10, [0, 1, 3, 4, 5, 10, 11, 13, 14, 16], 432),
        (10, [0, 1, 3, 4, 7, 10, 11, 13, 16, 17], 432),
        (9,  [1, 3, 4, 5, 7, 8, 10, 11, 16], 432),
        (9,  [1, 3, 4, 5, 10, 11, 13, 14, 16], 432),
    ]
    inc_out = []
    for m, idx, sz in targets:
        sgr = [G57.bases[b] for b in idx]
        MC, _, _, _ = W.build_setting_mc(G57, sgr, max_exact=10000)
        cert, st, Gf, sec = certify_empty_W_highprec(G57, sgr, MC)
        rec = {"m": m, "idx": idx, "orbit_size": sz, "status": st, "sec": sec}
        if cert is not None:
            rec["n_cuts"] = len(cert["cuts"])
            gz_p = os.path.join(R5, "certs", f"e57_m{m}_emptyW.json.gz")
            b = json.loads(gzip.open(gz_p, "rt").read())
            by_i = {tuple(e["idx"]): e for e in b["entries"]}
            by_i[tuple(idx)] = {"idx": idx, "orbit_size": sz, "proof": cert}
            b["entries"] = [by_i[k] for k in sorted(by_i)]
            tmp = gz_p + ".tmp"
            with gzip.open(tmp, "wt", encoding="utf-8", compresslevel=9) as f:
                json.dump(b, f, separators=(",", ":"))
            os.replace(tmp, gz_p)
            print(f"  CERTIFIED m={m} {idx} exact_empty_W (n_cuts={len(cert['cuts'])}, {sec}s) -> total {len(b['entries'])}", flush=True)
        else:
            print(f"  m={m} {idx} -> {st} ({sec}s)", flush=True)
        inc_out.append(rec)

    print("=== 2. Adversarial Hesse-4-evading probe: titov_rev11 + u12 id=8,9,10 ===", flush=True)
    h4_vecs = [[G57.rays_c[r] for r in G57.bases[b]] for b in (0, 10, 12, 14)]

    # titov_rev11 (T0[0..10])
    sgr_t11 = [G57.titov_povms[t] for t in range(11)]
    used_t = sorted({r for s in sgr_t11 for r in s})
    g2l_t = {r: i for i, r in enumerate(used_t)}
    rv_t = [G57.rays_c[r] for r in used_t]
    sr_t = [tuple(g2l_t[r] for r in s) for s in sgr_t11]
    _mct = E.MinConfig(rv_t, sr_t, rset_masks=[b_or(s[0] for s in sr_t)], is_complete=False)
    t11_res = probe_titov_case("titov_rev11", rv_t, sr_t, _mct.lines, _mct.line_inc, h4_vecs, K=4, seed=11)
    print(f"  titov_rev11 -> {t11_res['status']} (n_evade_h4={t11_res['n_evade_h4']}, {t11_res['sec']}s)", flush=True)

    # Also test 3 u12 cross-copy Titov cases!
    rays_u, _ = E.load_lib("u12")
    r_c = [E.normalize(np.asarray(r, dtype=complex)) for r in rays_u]
    def find_u(v):
        vn = E.normalize(np.asarray(v, dtype=complex))
        for k, rk in enumerate(r_c):
            if abs(np.vdot(rk, vn)) > 1.0 - 1e-10:
                return k
        raise ValueError("not found")
    t0_u = [tuple(find_u(G57.rays_c[r]) for r in tp) for tp in G57.titov_povms]
    t1_u = [tuple(find_u(np.diag([1.0, 1.0, 1j]) @ G57.rays_c[r]) for r in tp) for tp in G57.titov_povms]
    t2_u = [tuple(find_u(np.diag([1.0, 1j, 1j]) @ G57.rays_c[r]) for r in tp) for tp in G57.titov_povms]

    u_cases = [
        (8, "u12_10T0_plus_1crossT", t0_u[:10] + [t1_u[3]]),
        (9, "u12_10T0_plus_1crossT", t0_u[:10] + [t1_u[10]]),
        (10, "u12_9T0_plus_2crossT", t0_u[:9] + [t1_u[3], t2_u[6]]),
    ]
    u_out = []
    for cid, tag, sgr in u_cases:
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        rv = [r_c[x] for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        _mc0 = E.MinConfig(rv, sr, rset_masks=[b_or(s[0] for s in sr)], is_complete=False)
        r = probe_titov_case(f"id={cid}_{tag}", rv, sr, _mc0.lines, _mc0.line_inc, h4_vecs, K=4, seed=100+cid)
        row = {"id": cid, "tag": tag, "m": 11, "n_bases": 0, "n_povms": 11, "target": 4,
               "status": r["status"], "n_evade_h4": r["n_evade_h4"], "pool_nw": r["pool_nw"], "sec": r["sec"]}
        for kk in ("best_lb", "lp", "max_clique", "n_S", "nodes", "dead_word", "clique_words"):
            if kk in r:
                row[kk] = r[kk]
        print(f"  u12 id={cid} {tag} -> {row['status']} (n_ev={row['n_evade_h4']}, {row['sec']}s) extra={ {k:row[k] for k in ('best_lb','n_S','max_clique') if k in row} }", flush=True)
        u_out.append(row)

    # Update hybrid_u12_cross_titov.json
    up = os.path.join(R5, "results", "hybrid_u12_cross_titov.json")
    prev = json.load(open(up))
    upd = {r["id"]: r for r in u_out}
    for i, row in enumerate(prev):
        if row["id"] in upd:
            prev[i] = upd[row["id"]]
    with open(up, "w") as f:
        json.dump(prev, f, indent=2)
    print("  u12 updated counts:", dict(Counter(r["status"] for r in prev)), flush=True)

    # Update positive_controls.json titov_rev11
    pcp = os.path.join(R5, "results", "positive_controls.json")
    pc = json.load(open(pcp))
    t11_clean = {k: v for k, v in t11_res.items() if k != "S_words"}
    t11_clean["n_povms"] = 11; t11_clean["outcomes_per_povm"] = 4
    pc["titov_rev11"] = t11_clean
    with open(pcp, "w") as f:
        json.dump(pc, f, indent=2)

    # Update tail_resolutions.json
    trp = os.path.join(R5, "results", "tail_resolutions.json")
    tr = json.load(open(trp))
    tr["remaining_5_inconclusive_final"] = inc_out
    tr["u12_cross_titov_adversarial_h4"] = u_out
    tr["positive_controls_summary"]["titov_rev11"] = t11_clean
    with open(trp, "w") as f:
        json.dump(tr, f, indent=2)
    print("DONE close_final_tails!", flush=True)


if __name__ == "__main__":
    main()
