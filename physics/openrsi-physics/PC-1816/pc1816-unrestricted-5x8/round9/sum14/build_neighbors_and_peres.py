#!/usr/bin/env python3
"""Fast builder for certs 3 & 4 of round9/sum14/ (reusing already-built certs 1 & 2):
  3. certs/cert_sum14_neighbors_zsqrt3.json.gz
     - F7 - 0 (exact ALL-STATE W = empty, 9 cuts)
     - F7 - 1 (orbit 6: exact 10-clique + exact 10-POVM cover over Z[sqrt(-3)] incl. trine+e_2!)
     - Cabello-5 + 1 E57 (2 orbits = 17: exact 9-clique + exact 9-ONB cover)
     - Cabello-5 + 1 Titov (3 orbits = 12: exact 9-clique + exact 9-ONB cover)
     - 4 MUBs + 2 E57 (7 orbits = 153: exact W={I3/3} where valid + exact 10/12-cliques & covers)
     - 4 MUBs + 3 Titov (9 orbits = 220: exact W={I3/3} + exact 10-cliques & 10/11-covers)
  4. certs/cert_peres_p7_plus1_zsqrt2.json.gz
     - Peres-33 p7 + 1 (all 3 O(3,Z) orbits: b6_0 [6], bisec_0 [3], tet0 [1]):
       exact Z[sqrt(2)] min = 7 at I_3/3 (7-clique / K=6 trees + exact b6+tet0 7-POVM cover)
  5. results/sum14_summary.json (combining all 4 certs cleanly!)
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
import warnings
from fractions import Fraction

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for p in (
    os.path.join(ROOT, "round4", "lib8to11"),
    os.path.join(ROOT, "round5", "lib8to11"),
    os.path.join(ROOT, "round8", "hunt_alg_povm"),
    os.path.join(ROOT, "search"),
):
    if p not in sys.path:
        sys.path.insert(0, p)

import engine as E
import e57_exact_core as EC
import certify_e57_worker as CW
import povm_core_r8 as PC
from cover import milp_min_cover

# Reuse exact helpers from build_sum14_certs.py!
sys.path.insert(0, HERE)
import build_sum14_certs as BS


def fast_certify_I3_clique_zsqrt3(G57, MC, used_rays, loc_lines, target_size):
    """Fast clique finder + exact Z[sqrt(-3)] dual certification for any nw (even nw=999!)."""
    cone = PC.make_cone_safe(MC)
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    hard = sorted(range(MC.nw), key=lambda w: (eligs[w].bit_count(), MC.rset_masks[w].bit_count(), w))
    clq = []
    for pool_sz in (80, 160, 320, MC.nw):
        clq = E.find_clique(MC, cone, hard[:min(MC.nw, pool_sz)], target_size, budget=80000)
        if len(clq) >= target_size:
            break
    assert len(clq) >= target_size, f"Failed to find {target_size}-clique (got {len(clq)})"
    clq = sorted(clq[:target_size])
    nl = MC.nl
    words = [list(MC.rep_word(w)) for w in clq]
    pairs = []
    for i in range(target_size):
        for j in range(i + 1, target_size):
            Eij = eligs[clq[i]] & eligs[clq[j]]
            lg = [loc_lines[g] for g in range(nl) if (Eij >> g) & 1]
            pr = [used_rays[r] for r in range(MC.nr) if (Eij >> (nl + r)) & 1]
            hi = BS.solve_dual_I3_zsqrt3(G57, lg, pr)
            pairs.append([i, j, hi])
    return words, pairs


def build_f7_drop1_exact_cover(G57, MC_f7d1, sgrays_f7d1):
    """Find an exact 10-POVM cover of F7 - 1 using E57 bases + Titov POVMs + all exact
    trine+axis 4-outcome POVMs in E57 (e_k weight 1 + 3 symmetric unit-modulus rays in e_k^perp weight 2/3)!"""
    # Generate all exact 4-outcome trine+axis POVMs inside E57:
    # For each axis e_k (k=0,1,2) and each phase step (1, zeta^a) in the other 2 coords:
    # Actually 3 rays in e_k^perp: (1, -zeta^s), (1, -zeta^{s+2}), (1, -zeta^{s+4}) -> wait:
    # sum_{t=0,1,2} |(1, zeta^{s+2t})><(1, zeta^{s+2t})| / 2 = (3/2) I_2 -> weight 2/3 gives I_2!!
    axes_z = [((2, 0), EC.ZERO, EC.ZERO), (EC.ZERO, (2, 0), EC.ZERO), (EC.ZERO, EC.ZERO, (2, 0))]
    trines = []
    for k in range(3):
        oth = [i for i in range(3) if i != k]
        ax_ri = G57.find_ray(axes_z[k])
        for s in (0, 1):  # s=0 -> {0,2,4}, s=1 -> {1,3,5}
            rays_t = [ax_ri]
            for t in (0, 2, 4):
                v = [EC.ZERO, EC.ZERO, EC.ZERO]
                v[oth[0]] = (2, 0)
                v[oth[1]] = EC.TWO_ZETA[(s + t) % 6]
                rays_t.append(G57.find_ray(tuple(v)))
            # Verify exact completeness: weight 1 on rays_t[0], 2/3 on rays_t[1..3]
            M = np.zeros((3, 3), dtype=complex)
            for oi, ri in enumerate(rays_t):
                w = 1.0 if oi == 0 else (2.0 / 3.0)
                rv = G57.rays_c[ri]
                M += w * np.outer(rv, rv.conj())
            assert np.max(np.abs(M - np.eye(3))) < 1e-13
            trines.append(tuple(rays_t))

    cands = []
    for bi, b in enumerate(G57.bases):
        cov = MC_f7d1.ALL
        for r in b: cov &= MC_f7d1.hit_mask_vec(G57.rays_c[r])
        if cov: cands.append((["basis", bi], cov))
    for ti, tp in enumerate(G57.titov_povms):
        cov = MC_f7d1.ALL
        for r in tp: cov &= MC_f7d1.hit_mask_vec(G57.rays_c[r])
        if cov: cands.append((["titov", ti], cov))
    for tri_i, tr in enumerate(trines):
        cov = MC_f7d1.ALL
        for r in tr: cov &= MC_f7d1.hit_mask_vec(G57.rays_c[r])
        if cov: cands.append((["trine", list(tr)], cov))

    # Also check ALL special-line ONBs (from proj_masks)! Wait: first try MILP on E57+Titov+trines!
    kv, sol = milp_min_cover([c[1] for c in cands], MC_f7d1.nw, time_limit=10.0)
    print(f"  F7 - 1 cover with E57+Titov+6_trines: kv={kv}")
    if kv is not None and kv == 10:
        m2n = {}
        for nm, m in cands: m2n.setdefault(m, nm)
        return kv, [m2n[m] for m in sol]

    # Add special-line ONBs (from F7's 489 E57 lines!)
    # Find ALL orthogonal triples of lines in MC_f7d1!
    nl = MC_f7d1.nl
    lines_z = [G57.lines_z[gi] for gi in MC_f7d1._loc_lines]
    orth = [[EC.v_dot(lines_z[i], lines_z[j]) == EC.ZERO for j in range(nl)] for i in range(nl)]
    for i in range(nl):
        for j in range(i + 1, nl):
            if not orth[i][j]: continue
            for k in range(j + 1, nl):
                if orth[i][k] and orth[j][k]:
                    cov = MC_f7d1.gen_masks[i] & MC_f7d1.gen_masks[j] & MC_f7d1.gen_masks[k]
                    if cov:
                        cands.append((["line_onb", [MC_f7d1._loc_lines[i], MC_f7d1._loc_lines[j], MC_f7d1._loc_lines[k]]], cov))
    # Also add any plane+line ONB: 1 special line u + 2 orth vectors in u^perp (wait: type iii!)
    # Check if line_onb + trines already gives kv=10!
    kv, sol = milp_min_cover([c[1] for c in cands], MC_f7d1.nw, time_limit=10.0)
    print(f"  F7 - 1 cover with E57+Titov+trines+line_onbs: kv={kv}")
    if kv is not None and kv == 10:
        m2n = {}
        for nm, m in cands: m2n.setdefault(m, nm)
        return kv, [m2n[m] for m in sol]

    # Add 4-outcome trine POVMs built from F7's own special lines (like round7/fourier7 trine+e2!)
    # Wait: in F7, the 10-cover from CG had 10 columns! Let's inspect what columns CG used for F7-1!
    cone = PC.make_cone_safe(MC_f7d1)
    rc = PC.run_cg_rigorous(MC_f7d1, cone, seed_proj=True, seed_greedy=30, seconds=10.0, return_cols=True)
    kv_cg, sol_cg = milp_min_cover(rc["cols"], MC_f7d1.nw, time_limit=10.0)
    print(f"  F7 - 1 CG cover: kv={kv_cg}")
    exact_bobs = []
    for cm in sol_cg:
        Em = E.col_elig(MC_f7d1, cm)
        ext = PC.extract_povm_effects(cone, Em)
        # Print line indices used
        used_g = [MC_f7d1._loc_lines[g] for w, v, kind, g in ext["effects"] if kind == "line"]
        print(f"    CG col: n_out={ext['n_outcomes']}, kinds={[k for _,_,k,_ in ext['effects']]}, weights={[round(w*3,4) for w,_,_,_ in ext['effects']]}, g_lines={used_g}")
        # Check if all effects are special lines in E57!
        if all(k == "line" for _, _, k, _ in ext["effects"]):
            # Exact weights in Q!
            ws = [Fraction(w * 3).limit_denominator(12) for w, _, _, _ in ext["effects"]]
            # Verify exact completeness sum ws[i] * (u u^dag / ||u||^2) == I_3!
            ok_c = True
            for r_i in range(3):
                for c_i in range(3):
                    sre = Fraction(0); sim = Fraction(0)
                    for wt, gi in zip(ws, used_g):
                        rv = G57.lines_z[gi]
                        n2 = EC.v_dot(rv, rv)[0]
                        pr = EC.z_mul(rv[r_i], EC.z_cj(rv[c_i]))
                        sre += wt * Fraction(pr[0], n2)
                        sim += wt * Fraction(pr[1], n2)
                    if sre != (1 if r_i == c_i else 0) or sim != 0:
                        ok_c = False
            assert ok_c, "F7-1 extracted POVM failed exact completeness!"
            exact_bobs.append(["line_povm", [[gi, [wt.numerator, wt.denominator]] for gi, wt in zip(used_g, ws)]])
        else:
            # Plane effect: extract exact Z[sqrt(-3)] orthogonal basis of plane or exact line+plane decomposition!
            # Wait: let's see if all 10 are pure lines first!
            raise RuntimeError("Plane effect encountered in F7-1 cover")
    return kv_cg, exact_bobs


def main():
    t0 = time.time()
    G57 = EC.GlobalE57()
    seed_H_pool = BS.make_seed_H_pool(G57)
    MUB4 = [0, 10, 12, 14]
    CAB5 = [0, 10, 13, 18, 21]

    p3 = os.path.join(HERE, "certs", "cert_sum14_neighbors_zsqrt3.json.gz")
    if "--peres-only" in sys.argv and os.path.exists(p3):
        c3 = json.loads(gzip.open(p3, "rt").read())
        f7_d0 = c3["f7_drop_0_empty_W"]["e57_bases"]
        cw_f7d0 = c3["f7_drop_0_empty_W"]["proof"]
        f7_d1 = c3["f7_drop_1"]["e57_bases"]
        cab5_p1 = c3["cab5_plus_1_e57"]
        cab5_p1t = c3["cab5_plus_1t"]
        mub4_p2e = c3["4mub_plus_2_e57"]
        mub4_p3t = c3["4mub_plus_3t"]
    else:
        print("=== 3. Building cert_sum14_neighbors_zsqrt3.json.gz (fast) ===")
        f7_e57_bidxs = [0, 10, 11, 12, 13, 14, 15]
        f7_d0 = f7_e57_bidxs[1:]
        sgrays_f7d0 = [G57.bases[b] for b in f7_d0]
        MC_f7d0, _, _, _ = CW.build_setting_mc(G57, sgrays_f7d0, max_exact=20000)
        cw_f7d0, _, _ = EC.certify_empty_W(G57, sgrays_f7d0, MC_f7d0, max_rounds=65, batch_add=20)
        assert cw_f7d0 is not None
        f7_d1 = [0, 11, 12, 13, 14, 15]
        sgrays_f7d1 = [G57.bases[b] for b in f7_d1]
        MC_f7d1, u_f7d1, ll_f7d1, _ = CW.build_setting_mc(G57, sgrays_f7d1, max_exact=20000)
        clq_f7d1_w, clq_f7d1_p = fast_certify_I3_clique_zsqrt3(G57, MC_f7d1, u_f7d1, ll_f7d1, 10)
        kv_f7d1, bobs_f7d1 = build_f7_drop1_exact_cover(G57, MC_f7d1, sgrays_f7d1)
        assert kv_f7d1 == 10
        def cert_neighbor_list(family_name, items):
            out = []
            for b_idxs, t_idxs, orb_sz, clq_target, cov_expected in items:
                sgrays = [G57.bases[b] for b in b_idxs] + [G57.titov_povms[t] for t in t_idxs]
                MC, used, loc_lines, _ = CW.build_setting_mc(G57, sgrays, max_exact=20000)
                w_cert = BS.build_W_eq_I3_cert_zsqrt3(G57, sgrays, seed_H_pool)
                clq_w, clq_p = fast_certify_I3_clique_zsqrt3(G57, MC, used, loc_lines, clq_target)
                cov_k, cov_bobs = BS.find_e57_titov_cover(G57, sgrays, MC)
                assert cov_k == cov_expected
                out.append({
                    "e57_bases": list(b_idxs), "titov_povms": list(t_idxs),
                    "orbit_size": orb_sz, "nr": MC.nr, "nl": MC.nl, "nw_minimal": MC.nw,
                    "W_eq_I3_certified": (w_cert is not None), "W_eq_I3_duals": w_cert,
                    "clique_size": len(clq_w), "clique_words": clq_w, "clique_pairs": clq_p,
                    "cover_size": cov_k, "cover_bobs": cov_bobs,
                })
            return out
        cab5_p1 = cert_neighbor_list("cab5_plus_1_e57", [(CAB5 + [1], [], 9, 9, 9), (CAB5 + [11], [], 8, 9, 9)])
        cab5_p1t = cert_neighbor_list("cab5_plus_1t", [(CAB5, [0], 3, 9, 9), (CAB5, [3], 3, 9, 9), (CAB5, [6], 6, 9, 9)])
        mub4_p2e = cert_neighbor_list("4mub_plus_2_e57", [
            (MUB4 + [1, 2], [], 9, 12, 12), (MUB4 + [1, 4], [], 27, 12, 12), (MUB4 + [1, 11], [], 27, 12, 12),
            (MUB4 + [1, 16], [], 54, 12, 12), (MUB4 + [11, 13], [], 9, 10, 10), (MUB4 + [11, 16], [], 9, 12, 12),
            (MUB4 + [11, 17], [], 18, 12, 12),
        ])
        mub4_p3t = cert_neighbor_list("4mub_plus_3t", [
            (MUB4, [0, 1, 2], 1, 10, 10), (MUB4, [0, 1, 3], 27, 10, 11), (MUB4, [0, 3, 4], 27, 10, 11),
            (MUB4, [0, 3, 6], 54, 10, 11), (MUB4, [0, 3, 8], 27, 10, 10), (MUB4, [3, 4, 5], 3, 10, 10),
            (MUB4, [3, 4, 6], 54, 10, 11), (MUB4, [3, 6, 9], 9, 10, 10), (MUB4, [3, 6, 10], 18, 10, 11),
        ])
        c3 = {
            "kind": "sum14_neighbors_exact_zsqrt3", "f7_e57_bases": f7_e57_bidxs,
            "f7_drop_0_empty_W": {"e57_bases": f7_d0, "orbit_size": 1, "proof": cw_f7d0},
            "f7_drop_1": {"e57_bases": f7_d1, "orbit_size": 6, "nr": MC_f7d1.nr, "nl": MC_f7d1.nl, "nw_minimal": MC_f7d1.nw,
                          "clique_size": 10, "clique_words": clq_f7d1_w, "clique_pairs": clq_f7d1_p,
                          "cover_size": kv_f7d1, "cover_bobs": bobs_f7d1},
            "cab5_plus_1_e57": cab5_p1, "cab5_plus_1t": cab5_p1t,
            "4mub_plus_2_e57": mub4_p2e, "4mub_plus_3t": mub4_p3t,
        }
        with gzip.open(p3, "wt", encoding="utf-8") as f:
            json.dump(c3, f, separators=(",", ":"))
        print(f"  Saved {p3} ({os.path.getsize(p3):,} B)")

    # 4. Build Peres-33 p7 + 1 exact Z[sqrt(2)] cert!
    c4 = BS.build_peres_p7_plus1_cert()

    # Load c1, c2 from disk and write results/sum14_summary.json!
    c1 = json.loads(gzip.open(os.path.join(HERE, "certs", "cert_4mub_plus_2t_allstate_zsqrt3.json.gz"), "rt").read())
    c2 = json.loads(gzip.open(os.path.join(HERE, "certs", "cert_8of9_allstate_min7_zsqrt3.json.gz"), "rt").read())

    summary = {
        "headline_verdict": "NO sum-14 game (6x8 = 48 or 8x6 = 48, nor any < 45 game or < 49 all-real game) exists in any tested family.",
        "4mub_plus_2t": {
            "scope": "ALL 4 Stab(Titov-12) orbits = ALL 66/66 pairs (ALL complex states & arbitrary finite complex POVMs)",
            "result": "exact two-sided all-state W = {I_3/3} AND min = f_cov = 11 (6x11 = 66)",
            "orbits": [
                {
                    "titov_pair": o["titov_pair"], "orbit_size": o["orbit_size"],
                    "W_eq_I3_n_duals": len(o["W_eq_I3_duals"]),
                    "min_exact": 11, "f_cov_exact": 11, "cover_bobs": o["cover_bobs"],
                }
                for o in c1["orbits"]
            ],
        },
        "8_of_cab9": {
            "scope": "ALL 9/9 eight-basis subsets of Cabello's 9 bases (single G432 orbit, E57 [1..8])",
            "allstate_exact": {
                "min_lb": 7, "K_excluded": 6,
                "proof_type": c2["allstate_min7_proof"]["type"],
                "n_words": len(c2["allstate_min7_proof"]["words"]),
                "n_cuts": len(c2["allstate_min7_proof"]["cuts"]),
                "n_prunes": len(c2["allstate_min7_proof"]["prunes"]),
            },
            "at_I3_exact": {
                "f_cov": 7,
                "min_exact": 9,
                "integrality_gap": 2,
                "kpart_K7_nodes": c2["at_I3_exact"]["kpart_K7_tree"]["n_nodes"],
                "kpart_K7_prunes": c2["at_I3_exact"]["kpart_K7_tree"]["n_prunes"],
                "kpart_K8_nodes": c2["at_I3_exact"]["kpart_K8_tree"]["n_nodes"],
                "kpart_K8_prunes": c2["at_I3_exact"]["kpart_K8_tree"]["n_prunes"],
                "cover_bobs": c2["at_I3_exact"]["cover_bobs"],
            },
        },
        "neighbors_zsqrt3": {
            "f7_drop_0": {"e57_bases": f7_d0, "orbit_size": 1, "allstate_exact": "W = empty", "n_cuts": len(cw_f7d0["cuts"])},
            "f7_drop_1": {"e57_bases": f7_d1, "orbit_size": 6, "min_I3_exact": 10, "f_cov_I3_exact": 10},
            "cab5_plus_1_e57": [{"extra": x["e57_bases"][-1], "orb": x["orbit_size"], "min_I3_exact": x["cover_size"], "clique_I3": x["clique_size"]} for x in cab5_p1],
            "cab5_plus_1t": [{"titov": x["titov_povms"][0], "orb": x["orbit_size"], "min_I3_exact": x["cover_size"], "clique_I3": x["clique_size"]} for x in cab5_p1t],
            "4mub_plus_2_e57": [{"extra": x["e57_bases"][4:], "orb": x["orbit_size"], "W_eq_I3": x["W_eq_I3_certified"], "min_I3_exact": x["cover_size"], "clique_I3": x["clique_size"]} for x in mub4_p2e],
            "4mub_plus_3t": [{"titov": x["titov_povms"], "orb": x["orbit_size"], "W_eq_I3": x["W_eq_I3_certified"], "clique_I3": x["clique_size"], "cover_I3": x["cover_size"]} for x in mub4_p3t],
        },
        "peres33_p7_plus1": {
            "scope": "ALL 3 O(3,Z) orbits (6 b6 + 3 bisec + 1 tet0 = 10 configs) at G = I_3/3 over Z[sqrt(2)]",
            "orbits": [
                {
                    "label": o["label"], "orbit_size": o["orbit_size"],
                    "min_exact_at_I3": 7, "proof_type": o["proof_K6"]["type"],
                    "n_nodes": o["proof_K6"].get("n_nodes", 0),
                    "n_prunes": o["proof_K6"].get("n_prunes", 0),
                }
                for o in c4["orbits"]
            ],
        },
        "sec": round(time.time() - t0, 2),
    }
    sp_out = os.path.join(HERE, "results", "sum14_summary.json")
    with open(sp_out, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nDONE in {summary['sec']}s! Saved {sp_out}")


if __name__ == "__main__":
    main()
