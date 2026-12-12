#!/usr/bin/env python3
"""Map W supports and probe non-maximal states strictly inside W (ALWAYS checking
G in W first and setting filter_seeds=True, per HANDOFF.md §6) for flagship
tightest near-misses across reversed real 5x11, real2, E57 m=8, u12 Cabello-9
non-E57 extensions, and gauss2. Also tests W-emptiness on a 20-orbit sample of
dead_at_I E57 m=8 orbits, and verifies the exact number of G1728-equivalent
copies of Cabello's NINE inside u12.

NUMERICAL (Clarabel SOCP + HiGHS LP, float64 tol=1e-9).
"""
import itertools
import json
import os
import random
import sys
import time

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import engine as E  # noqa: E402
import run_u12_gauss2 as RUG  # noqa: E402
from cover import maximal_masks  # noqa: E402


def probe_config_W_and_states(label, lib, idx, target, n_states=4, cg_sec=18.0, check_w_sub=None):
    t0 = time.time()
    rays, bases = E.load_lib(lib)
    used = sorted({r for b in idx for r in bases[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [rays[r] for r in used]
    sridx = [tuple(rmap[r] for r in bases[b]) for b in idx]
    masks, total = E.compute_minimal_rayset_masks(sridx, max_total=12000)
    is_comp = True
    if masks is None or (check_w_sub is not None and total > check_w_sub):
        masks, total, is_comp = E.sample_minimal_rayset_masks(sridx, check_w_sub or 2500, seed=7)
    MC = E.MinConfig(rvecs, sridx, rset_masks=masks, is_complete=is_comp)
    MC.total_min_raysets = total
    w = E.map_W_supports(MC, check_imag=(not MC.is_real))
    if w.get("empty"):
        return {"label": label, "lib": lib, "idx": list(idx), "m": len(idx), "target": target,
                "W_empty": True, "nw": MC.nw, "total": total, "complete_W": is_comp,
                "sec": round(time.time() - t0, 2)}
    sup = {k: round(float(v), 5) for k, v in w["supports"].items()}
    # Collect distinct non-maximal G strictly in W (both extreme points and 0.6 blends toward I/3)
    I3 = np.eye(3, dtype=complex) / 3.0
    cands = []
    for nm, Gext in w["samples"]:
        for alpha in (0.6, 0.95):
            G = alpha * Gext + (1.0 - alpha) * I3
            G = (G + G.conj().T) / 2.0
            G /= np.trace(G).real
            d = float(np.linalg.norm(G - I3))
            if d < 1e-4:
                continue
            if all(np.linalg.norm(G - G2) > 5e-3 for _, G2 in cands):
                cands.append((f"{nm}_a{alpha}", G))
    # Build smaller CG subconfig if MC.nw > 800
    if MC.nw > 800:
        import run_e57_9to11 as R911
        hs = R911.hard_sample_words(rvecs, sridx, MC.lines, MC.line_inc, n_total=350, seed=13)
        MC_cg = E.MinConfig(rvecs, sridx, rset_masks=hs, is_complete=False,
                            precomp_gens=(MC.lines, MC.line_inc))
    else:
        MC_cg = MC
    pm_I = MC_cg.proj_masks(include_type_iii=False)
    samples_out = []
    for nm, G in cands[:n_states]:
        inW, dead_i = E.check_in_W(MC, G)
        if not inW:
            samples_out.append({"name": nm, "in_W": False, "dead_i": dead_i})
            continue
        cG = E.FastCone(MC_cg, G=G)
        # Try fast clique first! (Huge speedup away from I/3 since cover jumps!)
        cl = E.find_clique(MC_cg, cG, list(range(min(65, MC_cg.nw))), target + 1, budget=30000)
        ev = sorted(np.linalg.eigvalsh((G + G.conj().T) / 2.0).real.tolist(), reverse=True)
        if len(cl) >= target + 1:
            samples_out.append({
                "name": nm, "in_W": True, "dist_I3": round(float(np.linalg.norm(G - I3)), 5),
                "eig": [round(x, 5) for x in ev],
                "method": "clique", "best_lb": float(len(cl)), "status": "excluded_clique",
            })
            continue
        # Otherwise run CG with filter_seeds=True!
        rc = E.run_cg(MC_cg, cG, init_cols=pm_I, filter_seeds=True,
                      stop_lb=target + 0.05, seconds=cg_sec, max_iter=80, node_budget=20000, multi_col=6)
        samples_out.append({
            "name": nm, "in_W": True, "dist_I3": round(float(np.linalg.norm(G - I3)), 5),
            "eig": [round(x, 5) for x in ev],
            "n_seeds": rc["n_seeds"], "n_seeds_feasible": rc["n_seeds_feasible"],
            "method": "cg", "best_lb": round(rc["best_lb"], 6),
            "lp_restricted": round(rc["lp_restricted"], 6) if rc["lp_restricted"] is not None else None,
            "status": rc["status"], "t": rc["time"],
        })
    # Summarize support ranges concisely
    diag_min = min(sup[f"G{i}{i}_min"] for i in range(3))
    diag_max = max(sup[f"G{i}{i}_max"] for i in range(3))
    re_max = max(abs(sup[f"ReG{i}{j}_{s}"]) for i, j in ((0,1),(0,2),(1,2)) for s in ("min","max"))
    im_max = max((abs(sup[f"ImG{i}{j}_{s}"]) for i, j in ((0,1),(0,2),(1,2)) for s in ("min","max") if f"ImG{i}{j}_{s}" in sup), default=0.0)
    res = {
        "label": label, "lib": lib, "idx": list(idx), "m": len(idx), "target": target,
        "W_empty": False, "nw": MC.nw, "total_min_raysets": total, "complete_W": is_comp,
        "W_active": w["n_active"],
        "diag_range": [diag_min, diag_max], "max_abs_Re_off": re_max, "max_abs_Im_off": im_max,
        "supports": sup, "state_samples": samples_out, "sec": round(time.time() - t0, 2),
    }
    print(f"  [{label}] diag={res['diag_range']} max|Re|={re_max} max|Im|={im_max} "
          f"samples={[(s['name'], s.get('status'), s.get('best_lb')) for s in samples_out]} ({res['sec']}s)", flush=True)
    return res


def main():
    out = {}
    # 1. Exact count of G1728-equivalent copies of Cabello's NINE inside u12
    rays_u, bases_u = E.load_lib("u12")
    rays_e, bases_e = E.load_lib("e57")
    rk_u = {RUG.canon_key(r): i for i, r in enumerate(rays_u)}
    bk_u = {frozenset(b): i for i, b in enumerate(bases_u)}
    e57_in_u12 = [bk_u[frozenset(rk_u[RUG.canon_key(rays_e[r])] for r in bas)] for bas in bases_e]
    cab9 = tuple(sorted(e57_in_u12[1:10]))
    g1728 = RUG.u12_monomial_group(rays_u, bases_u)
    copies = sorted({tuple(sorted(bp[b] for b in cab9)) for bp in g1728})
    max_ov = max(len(set(a) & set(b)) for a, b in itertools.combinations(copies, 2))
    min_union = min(len(set(a) | set(b)) for a, b in itertools.combinations(copies, 2))
    out["u12_cab9_copies"] = {
        "group_order": len(g1728),
        "n_copies": len(copies),
        "copies": [list(c) for c in copies],
        "max_pairwise_overlap": max_ov,
        "min_pairwise_union": min_union,
        "disjoint_ext10_total": len(copies) * 58 if min_union > 10 else None,
        "disjoint_ext11_total": len(copies) * 1653 if min_union > 11 else None,
    }
    print("u12 Cabello-9 copies:", out["u12_cab9_copies"], flush=True)

    # 2. Check off-diagonal & G00_max_a0.5 samples on reversed real 5x11
    print("\n=== Reversed real 5x11 extra non-maximal state samples ===", flush=True)
    rvecs, irays, sridx, swts, a5_vecs, a5_int = E.load_real5x11_reversed()
    ms9, _ = E.compute_minimal_rayset_masks(sridx[:9])
    lines, line_inc = E.build_generators(rvecs, tol=1e-9)
    # Use active W check on 1600+size7 words for speed, then verify G in ALL 46,656!
    all_46k = [rm | (1 << r9) | (1 << r10) for rm in ms9 for r9 in sridx[9] for r10 in sridx[10]]
    MC_all = E.MinConfig(rvecs, sridx, rset_masks=all_46k, is_complete=True, precomp_gens=(lines, line_inc))
    import run_e57_9to11 as R911
    hs_rev = R911.hard_sample_words(rvecs, sridx, lines, line_inc, n_total=250, seed=5)
    MC_rev_s = E.MinConfig(rvecs, sridx, rset_masks=hs_rev, is_complete=False, precomp_gens=(lines, line_inc))
    pm_rev = MC_rev_s.proj_masks(include_type_iii=False)
    rev_pts = [
        ("G00_max_a0.5_recheck", np.diag([0.34667, 0.33421, 0.31912])),
        ("diag_036_032_032", np.diag([0.36, 0.32, 0.32])),
        ("off_01_003", np.array([[1/3, 0.03, 0], [0.03, 1/3, 0], [0, 0, 1/3]])),
        ("off_02_003", np.array([[1/3, 0, 0.03], [0, 1/3, 0], [0.03, 0, 1/3]])),
        ("off_all_002", np.array([[1/3, 0.02, 0.02], [0.02, 1/3, 0.02], [0.02, 0.02, 1/3]])),
    ]
    rev_out = []
    for nm, G in rev_pts:
        inW, di = E.check_in_W(MC_all, G)
        if not inW:
            rev_out.append({"name": nm, "in_W": False, "dead_i": di})
            print(f"  [rev5x11] {nm}: NOT in W", flush=True)
            continue
        cG = E.FastCone(MC_rev_s, G=G)
        cl = E.find_clique(MC_rev_s, cG, list(range(min(80, MC_rev_s.nw))), 5, budget=40000)
        if len(cl) >= 5:
            rec = {"name": nm, "in_W": True, "method": "clique", "best_lb": float(len(cl)), "status": "excluded_clique"}
        else:
            rc = E.run_cg(MC_rev_s, cG, init_cols=pm_rev, filter_seeds=True, stop_lb=4.05, seconds=20.0, max_iter=80, node_budget=25000, multi_col=6)
            rec = {"name": nm, "in_W": True, "method": "cg", "n_seeds_feasible": rc["n_seeds_feasible"],
                   "best_lb": round(rc["best_lb"], 6), "lp_restricted": round(rc["lp_restricted"], 6), "status": rc["status"]}
        rev_out.append(rec)
        print(f"  [rev5x11] {nm}: {rec}", flush=True)
    out["rev5x11_extra_states"] = rev_out

    # 3. Tightest near-misses W & non-maximal states across e57, u12, real2, gauss2
    print("\n=== Near-miss W maps & non-maximal state probes ===", flush=True)
    targets = [
        ("e57_m8_8of9", "e57", [1, 2, 3, 4, 5, 6, 7, 8], 5, 4, None),
        ("e57_m8_0_7four_tight", "e57", [0, 11, 12, 14, 15, 16, 17, 19], 5, 4, 2500),
        ("e57_m8_367_5four_tight", "e57", [3, 6, 7, 10, 11, 12, 14, 16], 5, 4, 2500),
        ("e57_m8_purefour_sym3", "e57", [11, 12, 14, 15, 16, 17, 19, 20], 5, 4, 2500),
        ("u12_cab9_plus_newaxis", "u12", sorted(list(cab9) + [2]), 4, 4, None),
        ("u12_cab9_plus_0_newaxis", "u12", sorted(list(cab9) + [0, 2]), 4, 4, None),
        ("u12_cab9_plus_newfour", "u12", sorted(list(cab9) + [20]), 4, 4, None),
        ("real2_REAL9_22_23", "real2", [1, 2, 3, 4, 5, 6, 7, 12, 13, 22, 23], 4, 4, 2500),
        ("real2_REAL9_0_22", "real2", [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 22], 4, 4, None),
    ]
    # Add one tight gauss2 axis m=11 config
    g2_recs = [json.loads(l) for l in open(os.path.join(HERE, "results", "u12_gauss2.jsonl")) if '"gauss2"' in l]
    g2_alive = [r for r in g2_recs if r["status"] == "excluded_lb" and r["m"] == 11]
    g2_alive.sort(key=lambda r: r["best_lb"])
    if g2_alive:
        targets.append(("gauss2_m11_tight", "gauss2", g2_alive[0]["idx"], 4, 4, 2500))

    nm_out = []
    for lbl, lib, idx, tgt, ns, cap in targets:
        nm_out.append(probe_config_W_and_states(lbl, lib, idx, tgt, n_states=ns, cg_sec=15.0, check_w_sub=cap))
    out["nearmiss_W_and_states"] = nm_out

    # 4. Sample 20 dead_at_I E57 m=8 orbits to see how many are W=empty vs W!=empty missing I/3
    print("\n=== Checking W-emptiness on 20 sampled dead_at_I E57 m=8 orbits ===", flush=True)
    m8_dead = [json.loads(l) for l in open(os.path.join(HERE, "results", "e57_m8_final.jsonl")) if '"dead_at_I"' in l]
    rng = random.Random(314)
    samp_d = rng.sample(m8_dead, min(20, len(m8_dead)))
    n_empty = n_nonempty = 0
    dead_checks = []
    for r in samp_d:
        idx = r["idx"]
        mc = E.MinConfig.from_lib("e57", idx)
        sw = E.solve_W_active(mc, objective_D=None, max_rounds=30, batch_add=15)
        if sw["feasible"] is False:
            n_empty += 1
            dead_checks.append({"idx": idx, "W_empty": True})
        elif sw["feasible"] is True:
            n_nonempty += 1
            ev = sorted(np.linalg.eigvalsh((sw["G"] + sw["G"].conj().T) / 2.0).real.tolist(), reverse=True)
            dead_checks.append({"idx": idx, "W_empty": False, "sample_eig": [round(x, 4) for x in ev]})
        else:
            dead_checks.append({"idx": idx, "W_empty": None, "status": sw["status"]})
    print(f"  20 dead_at_I E57 m=8 sample: W_empty={n_empty}, W_nonempty_missing_I3={n_nonempty}", flush=True)
    out["e57_m8_dead_W_sample"] = {"sampled": len(samp_d), "W_empty": n_empty, "W_nonempty_missing_I3": n_nonempty, "details": dead_checks}

    with open(os.path.join(HERE, "results", "nonmax_probes.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("\nWrote results/nonmax_probes.json", flush=True)


if __name__ == "__main__":
    main()
