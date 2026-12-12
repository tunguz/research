#!/usr/bin/env python3
"""Initial comprehensive screening for Mission 2 (round9/sum14/):
Tests the sum-14 pattern (|X| + |Y| = 14) across:
  1. 4 MUBs + 2 Titov POVMs (all Stab(Titov-12) orbits of 66 pairs, m=6 vs K=8 & K=7)
  2. 8 of Cabello's 9 bases (E57 [1..8], m=8 vs K=6, at I_3/3 and extreme non-max G in W)
  3. Natural sum-14 neighbors:
     a. Cabello-5 + 1 E57 basis (17 extensions, m=6 vs K=8)
     b. F7 drop-1 (7 subsets, m=6 vs K=8)
     c. 4 MUBs + 2 E57 bases (153 pairs mod Stab(4MUB), m=6 vs K=8)
     d. Cabello-5 + 1 Titov POVM (12 hybrids, m=6 vs K=8)
     e. 4 MUBs + 3 Titov POVMs (220 triples mod Stab(Titov-12), m=7 vs K=7)
     f. Peres-33 p7 + 1 Peres-33 basis (9 remaining bases, m=8 vs K=6) + p7 + tet0 (m=8 vs K=6)
"""
import itertools
import json
import math
import os
import sys
import time
import warnings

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
import povm_core_r8 as PC
from cover import milp_min_cover


def eval_exact_opt_at_G(MC, target_K, G=None, cg_sec=12.0, seed=0):
    """Compute exact LP* (or tight lower bound) AND MILP upper bound at state G."""
    t0 = time.time()
    is_nonmax = (G is not None and float(np.linalg.norm(G - np.eye(3) / 3.0, "fro")) > 1e-7)
    G_use = (np.eye(3, dtype=complex) / 3.0) if G is None else np.asarray(G, dtype=complex)
    cone = PC.make_cone_safe(MC, G=G_use, tol=1e-9)
    for wi, rm in enumerate(MC.rset_masks):
        if not cone.in_K(rm):
            return {"in_W": False, "dead_wi": int(wi), "sec": round(time.time() - t0, 3)}
    rc = PC.run_cg_rigorous(
        MC, cone, seed_proj=(not is_nonmax), filter_seeds=is_nonmax,
        seed_greedy=24, stop_lb=None, seconds=cg_sec, max_iter=150,
        node_budget=50000, multi_col=5, check_singletons=True, mu_cut=1e-9, return_cols=True,
    )
    if rc["status"] == "dead":
        return {"in_W": False, "dead_wi": rc["dead_word_idx"], "sec": round(time.time() - t0, 3)}
    cols = rc.get("cols", [])
    milp_val, sol_cols = None, None
    if len(cols) <= 4000 and rc["lp_restricted"] is not None:
        kv, sc = milp_min_cover(cols, MC.nw, time_limit=10.0)
        if kv is not None:
            milp_val = int(kv)
            sol_cols = sc
    return {
        "in_W": True,
        "lp_lb": round(float(rc["best_lb"]), 6),
        "lp_ub": round(float(rc["lp_restricted"]), 6) if rc["lp_restricted"] is not None else None,
        "cg_complete": bool(rc["complete"]),
        "milp_val": milp_val,
        "n_cols": len(cols),
        "sec": round(time.time() - t0, 3),
        "hits_target_K": (milp_val is not None and milp_val <= target_K),
        "below_45": (milp_val is not None and MC.m * milp_val < 45),
    }


def make_e57_mc(G57, b_idxs, t_idxs=()):
    """Build MinConfig from E57 bases b_idxs and Titov POVMs t_idxs."""
    raw_sets = [G57.bases[b] for b in b_idxs] + [G57.titov_povms[t] for t in t_idxs]
    used = sorted({r for s in raw_sets for r in s})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [G57.rays_c[r] for r in used]
    sridx = [tuple(rmap[r] for r in s) for s in raw_sets]
    return PC.build_mc_r8(rvecs, sridx, max_exact=20000), used, sridx


def build_f7():
    zeta = np.exp(1j * np.pi / 3.0)
    w = zeta ** 2
    F = np.array([[w ** (j * k) for k in range(3)] for j in range(3)], dtype=complex) / math.sqrt(3.0)
    bases = [[np.eye(3, dtype=complex)[:, k] for k in range(3)]]
    for b in range(6):
        D = np.diag([1.0, 1.0, zeta ** b])
        U = D @ F
        bases.append([U[:, k] for k in range(3)])
    return bases


def build_peres33():
    """Build all 16 Peres-33 ONBs + tet0 from peres33_7x7_real_game_r8.json and standard Peres-33."""
    s2 = math.sqrt(2.0)
    # 33 rays of Peres: entries in {0, +-1, +-sqrt(2)} with specific orbits
    # Better: load directly from round8/hunt_alg_povm/hunt_p12_real_ks_r8.py or generate cleanly!
    # Standard Peres-33 rays:
    # (1,0,0) perm (3)
    # (1,+-1,0) perm (6)
    # (1,+-s2,0) perm (6)
    # (1,+-1,+-s2) perm (12)
    # (0,1,+-s2)... wait (1,+-s2,0) has 6 perms of (1,s2,0)? No: 3*2*2=12! Wait:
    # Let's count Peres-33 rays:
    #   (1,0,0) -> 3
    #   (1,+-1,0) -> 6
    #   (0,1,+-s2) -> 6*2 = 12? Let's just generate via {0, +-1, +-s2} of norm^2 in {1, 2, 3, 4}!
    # Actually let's check peres33_7x7_real_game_r8.json and round8/hunt_alg_povm/verify_zsqrt2_r8.py
    p7_path = os.path.join(ROOT, "round8", "hunt_alg_povm", "certs", "peres33_7x7_real_game_r8.json")
    d = json.loads(open(p7_path).read())
    def z2_vec(v):
        return np.array([a + b * s2 for a, b in v], dtype=complex)
    p7 = [[z2_vec(r) for r in b] for b in d["alice_z2"]]
    b6 = [[z2_vec(r) for r in b] for b in d["bob_z2"][:6]]
    tet0 = [z2_vec(r) for r in d["bob_z2"][6]]
    # Also rebuild the 3 dropped bisector bases from {0, +-1, +-s2}
    # Actually all 16 bases of Peres-33 = p7 (7) + b6 (6) + 3 bisector bases:
    # e_i, (e_j + e_k), (e_j - e_k)
    bisec = [
        [np.array([1, 0, 0], dtype=complex), np.array([0, 1, 1], dtype=complex), np.array([0, 1, -1], dtype=complex)],
        [np.array([0, 1, 0], dtype=complex), np.array([1, 0, 1], dtype=complex), np.array([1, 0, -1], dtype=complex)],
        [np.array([0, 0, 1], dtype=complex), np.array([1, 1, 0], dtype=complex), np.array([1, -1, 0], dtype=complex)],
    ]
    return p7, b6, bisec, tet0


def main():
    G57 = EC.GlobalE57()
    MUB4 = (0, 10, 12, 14)
    CAB5 = (0, 10, 13, 18, 21)
    NINE = tuple(range(1, 10))
    summary = {}

    # Build Stab(Titov-12) (order 108) inside G432
    tmap = {frozenset(tp): ti for ti, tp in enumerate(G57.titov_povms)}
    t_group = []
    for rp, bp in zip(G57.g432_rperms, G57.g432_bperms):
        t_img = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in G57.titov_povms]
        if all(x is not None for x in t_img):
            t_group.append((bp, tuple(t_img)))
    mub4_set = frozenset(MUB4)
    stab_mub4_in_t = [(bp, tp) for bp, tp in t_group if frozenset(bp[b] for b in MUB4) == mub4_set]
    stab_mub4_in_g432 = [bp for bp in G57.g432_bperms if frozenset(bp[b] for b in MUB4) == mub4_set]
    print(f"|Stab(Titov-12)|={len(t_group)}, |Stab(Titov-12) cap Stab(MUB4)|={len(stab_mub4_in_t)}, |Stab_G432(MUB4)|={len(stab_mub4_in_g432)}")

    # ==== 1. 4 MUBs + 2 Titov POVMs (m=6 vs K=8 & K=7) ====
    print("\n=== 1. 4 MUBs + 2 Titov POVMs (66 pairs) ===")
    orbits_2t = {}
    for pair in itertools.combinations(range(12), 2):
        # Canonical under Stab(Titov-12) cap Stab(MUB4) (actually check if all 108 preserve MUB4!)
        canon = min(tuple(sorted(tp[t] for t in pair)) for _, tp in stab_mub4_in_t)
        orbits_2t.setdefault(canon, []).append(pair)
    print(f"Found {len(orbits_2t)} orbits of 4MUB + 2T (sizes: {[len(v) for v in orbits_2t.values()]})")
    res_4mub2t = []
    for canon, members in sorted(orbits_2t.items()):
        MC, _, _ = make_e57_mc(G57, MUB4, canon)
        rI = eval_exact_opt_at_G(MC, target_K=8, G=None, cg_sec=15.0)
        wst, gs = PC.sample_extreme_W(MC, n_dirs=8, seed=11)
        nm_res = []
        for gi, Gv in enumerate(gs[:4]):
            sr = eval_exact_opt_at_G(MC, target_K=8, G=Gv, cg_sec=10.0, seed=100 + gi)
            sr["dist_I"] = round(float(np.linalg.norm(Gv - np.eye(3) / 3.0, "fro")), 6)
            sr["eig"] = [round(float(x), 6) for x in np.linalg.eigvalsh(Gv)]
            nm_res.append(sr)
        row = {
            "titov_pair": list(canon), "orbit_size": len(members),
            "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "comp": MC.is_complete,
            "at_I": rI, "w_status": wst, "n_extreme_G": len(gs), "nonmax": nm_res,
        }
        res_4mub2t.append(row)
        print(f"  4MUB + T{canon} (orb={len(members)}, nr={MC.nr}, nw={MC.nw}): "
              f"at_I={rI} | W={wst} n_ext={len(gs)} "
              f"nm_lbs={[x.get('lp_lb') for x in nm_res]} nm_milps={[x.get('milp_val') for x in nm_res]}")
    summary["4mub_plus_2t"] = res_4mub2t

    # ==== 2. 8 of Cabello's 9 bases (E57 [1..8], m=8 vs K=6) ====
    print("\n=== 2. 8 of Cabello's 9 bases (E57 [1..8], m=8 vs K=6) ===")
    MC_8of9, _, _ = make_e57_mc(G57, list(range(1, 9)))
    rI_8 = eval_exact_opt_at_G(MC_8of9, target_K=6, G=None, cg_sec=25.0)
    wst8, gs8 = PC.sample_extreme_W(MC_8of9, n_dirs=12, seed=21)
    nm8 = []
    for gi, Gv in enumerate(gs8[:6]):
        sr = eval_exact_opt_at_G(MC_8of9, target_K=6, G=Gv, cg_sec=12.0, seed=200 + gi)
        sr["dist_I"] = round(float(np.linalg.norm(Gv - np.eye(3) / 3.0, "fro")), 6)
        sr["eig"] = [round(float(x), 6) for x in np.linalg.eigvalsh(Gv)]
        nm8.append(sr)
    print(f"  8of9 [1..8] (nr={MC_8of9.nr}, nl={MC_8of9.nl}, nw={MC_8of9.nw}, comp={MC_8of9.is_complete}):")
    print(f"    at_I: {rI_8}")
    print(f"    W={wst8}, n_ext={len(gs8)}")
    for sr in nm8:
        print(f"    nonmax dI={sr['dist_I']} eig={sr['eig']}: lp_lb={sr.get('lp_lb')} lp_ub={sr.get('lp_ub')} milp={sr.get('milp_val')} complete={sr.get('cg_complete')}")
    summary["8_of_cab9"] = {"nr": MC_8of9.nr, "nl": MC_8of9.nl, "nw": MC_8of9.nw, "comp": MC_8of9.is_complete, "at_I": rI_8, "w_status": wst8, "nonmax": nm8}

    # ==== 3a. Cabello-5 + 1 E57 basis (17 extensions, m=6 vs K=8) ====
    print("\n=== 3a. Cabello-5 + 1 E57 basis (17 extensions, m=6 vs K=8) ===")
    cab5_set = frozenset(CAB5)
    stab_cab5 = [bp for bp in G57.g432_bperms if frozenset(bp[b] for b in CAB5) == cab5_set]
    orbs_c5p1 = {}
    for b in range(22):
        if b in cab5_set:
            continue
        c = min(bp[b] for bp in stab_cab5)
        orbs_c5p1.setdefault(c, []).append(b)
    res_c5p1 = []
    for c, mems in sorted(orbs_c5p1.items()):
        MC, _, _ = make_e57_mc(G57, list(CAB5) + [c])
        rI = eval_exact_opt_at_G(MC, target_K=8, G=None, cg_sec=15.0)
        row = {"extra_basis": c, "orbit_size": len(mems), "members": mems, "nr": MC.nr, "nw": MC.nw, "at_I": rI}
        res_c5p1.append(row)
        print(f"  Cab5 + b{c} (orb={len(mems)}, nw={MC.nw}): at_I={rI}")
    summary["cab5_plus_1_e57"] = res_c5p1

    # ==== 3b. F7 drop-1 (7 subsets, m=6 vs K=8) ====
    print("\n=== 3b. F7 drop-1 (7 subsets, m=6 vs K=8) ===")
    f7_bases = build_f7()
    res_f7d1 = []
    for drop_i in range(7):
        sub = [f7_bases[i] for i in range(7) if i != drop_i]
        rd, sd = PC.dedup_setting_rays(sub)
        MC = PC.build_mc_r8(rd, sd, max_exact=20000)
        rI = eval_exact_opt_at_G(MC, target_K=8, G=None, cg_sec=15.0)
        row = {"dropped": drop_i, "nr": MC.nr, "nw": MC.nw, "at_I": rI}
        res_f7d1.append(row)
        print(f"  F7 - {drop_i} (nw={MC.nw}): at_I={rI}")
    summary["f7_drop_1"] = res_f7d1

    # ==== 3c. 4 MUBs + 2 E57 bases (153 pairs mod Stab_G432(MUB4), m=6 vs K=8) ====
    print("\n=== 3c. 4 MUBs + 2 E57 bases (153 pairs mod Stab(MUB4), m=6 vs K=8) ===")
    rem_e57 = [b for b in range(22) if b not in mub4_set]
    orbs_m4e2 = {}
    for pair in itertools.combinations(rem_e57, 2):
        c = min(tuple(sorted(bp[b] for b in pair)) for bp in stab_mub4_in_g432)
        orbs_m4e2.setdefault(c, []).append(pair)
    print(f"Found {len(orbs_m4e2)} orbits of 4MUB + 2 E57 bases")
    res_m4e2 = []
    for c, mems in sorted(orbs_m4e2.items()):
        MC, _, _ = make_e57_mc(G57, list(MUB4) + list(c))
        rI = eval_exact_opt_at_G(MC, target_K=8, G=None, cg_sec=12.0)
        row = {"extra_bases": list(c), "orbit_size": len(mems), "nr": MC.nr, "nw": MC.nw, "at_I": rI}
        res_m4e2.append(row)
        print(f"  4MUB + E{c} (orb={len(mems)}, nw={MC.nw}): at_I={rI}")
    summary["4mub_plus_2_e57"] = res_m4e2

    # ==== 3d. Cabello-5 + 1 Titov POVM (12 hybrids, m=6 vs K=8) ====
    print("\n=== 3d. Cabello-5 + 1 Titov POVM (12 hybrids, m=6 vs K=8) ===")
    stab_cab5_t = [(bp, tp) for bp, tp in t_group if frozenset(bp[b] for b in CAB5) == cab5_set]
    orbs_c5t1 = {}
    for t in range(12):
        c = min(tp[t] for _, tp in stab_cab5_t)
        orbs_c5t1.setdefault(c, []).append(t)
    res_c5t1 = []
    for c, mems in sorted(orbs_c5t1.items()):
        MC, _, _ = make_e57_mc(G57, list(CAB5), (c,))
        rI = eval_exact_opt_at_G(MC, target_K=8, G=None, cg_sec=15.0)
        row = {"titov": c, "orbit_size": len(mems), "members": mems, "nr": MC.nr, "nw": MC.nw, "at_I": rI}
        res_c5t1.append(row)
        print(f"  Cab5 + T{c} (orb={len(mems)}, nw={MC.nw}): at_I={rI}")
    summary["cab5_plus_1t"] = res_c5t1

    # ==== 3e. 4 MUBs + 3 Titov POVMs (220 triples mod Stab(Titov-12), m=7 vs K=7) ====
    print("\n=== 3e. 4 MUBs + 3 Titov POVMs (220 triples, m=7 vs K=7) ===")
    orbs_3t = {}
    for trip in itertools.combinations(range(12), 3):
        c = min(tuple(sorted(tp[t] for t in trip)) for _, tp in stab_mub4_in_t)
        orbs_3t.setdefault(c, []).append(trip)
    print(f"Found {len(orbs_3t)} orbits of 4MUB + 3T (sizes: {[len(v) for v in orbs_3t.values()]})")
    res_4mub3t = []
    for c, mems in sorted(orbs_3t.items()):
        MC, _, _ = make_e57_mc(G57, MUB4, c)
        rI = eval_exact_opt_at_G(MC, target_K=7, G=None, cg_sec=15.0)
        row = {"titov_triple": list(c), "orbit_size": len(mems), "nr": MC.nr, "nw": MC.nw, "comp": MC.is_complete, "at_I": rI}
        res_4mub3t.append(row)
        print(f"  4MUB + T{c} (orb={len(mems)}, nw={MC.nw}): at_I={rI}")
    summary["4mub_plus_3t"] = res_4mub3t

    # ==== 3f. Peres-33 p7 + 1 (m=8 vs K=6) ====
    print("\n=== 3f. Peres-33 p7 + 1 (m=8 vs K=6) ===")
    p7, b6, bisec, tet0 = build_peres33()
    res_p7p1 = []
    extras = [(f"b6_{i}", b6[i]) for i in range(6)] + [(f"bisec_{i}", bisec[i]) for i in range(3)] + [("tet0", tet0)]
    for label, ext in extras:
        rd, sd = PC.dedup_setting_rays(p7 + [ext])
        MC = PC.build_mc_r8(rd, sd, max_exact=20000)
        rI = eval_exact_opt_at_G(MC, target_K=6, G=None, cg_sec=18.0)
        row = {"extra": label, "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "comp": MC.is_complete, "at_I": rI}
        res_p7p1.append(row)
        print(f"  p7 + {label} (nr={MC.nr}, nw={MC.nw}, comp={MC.is_complete}): at_I={rI}")
    summary["peres_p7_plus_1"] = res_p7p1

    out_path = os.path.join(HERE, "results", "screen_sum14_prelim.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print("\nSaved:", out_path)


if __name__ == "__main__":
    main()
