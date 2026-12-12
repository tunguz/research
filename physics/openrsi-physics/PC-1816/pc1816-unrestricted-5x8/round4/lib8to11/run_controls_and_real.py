#!/usr/bin/env python3
"""Deliverables 1 & 2:
1. Positive controls: Cabello's reversed 9 bases (LP=4, integral=5) and the
   reversed real 5x11 game (5 Alice projective bases cover all 3^9 * 8^2 =
   1,259,712 words of Bob's 11 settings = 9 projective bases + 2 eight-outcome
   POVMs at G = I/3).
2. Reversed real 5x11 game against T(11) = 4 at G = I/3 and across W (sampled
   non-maximal states, filter_seeds=True).
3. REAL9 = [1,2,3,4,5,6,7,12,13] (the 9 projective bases of real 5x11):
   - 8-basis subsets (all O(3,Z) orbits) vs T(8) = 5
   - REAL9 itself vs T(9) = 4 (at G = I/3 and non-maximal W samples)
   - ALL 17 ten-basis extensions REAL9 + [b] (all O(3,Z) orbits) vs T(10) = 4
   - ALL 136 eleven-basis extensions REAL9 + [b1, b2] (all O(3,Z) orbits) vs T(11) = 4
   - ALL eleven-basis real2 orbits containing >= 9 of REAL9 + [0] vs T(11) = 4
   - High-incidence real2 8..11-basis configs containing shared-ray Peres/CK bases
"""
import itertools
import json
import os
import sys
import time
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import engine as E  # noqa: E402
from cover import maximal_masks, milp_min_cover  # noqa: E402

REAL9 = [1, 2, 3, 4, 5, 6, 7, 12, 13]
REAL10_0 = [0] + REAL9
PERES12 = [8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21]
ROT4 = [22, 23, 24, 25]


def o3z_basis_perms_real2():
    """Projective O(3, Z) (signed coordinate permutations, order 24) on real2's 26 bases."""
    rays, bases = E.load_lib("real2")
    def key(v):
        vr = np.asarray(v.real, dtype=float)
        for x in vr:
            if abs(x) > 1e-6:
                vr = -vr if x < 0 else vr
                break
        vr = vr / np.linalg.norm(vr)
        return tuple(np.round(vr, 6).tolist())
    rk = {key(r): i for i, r in enumerate(rays)}
    bk = {frozenset(b): i for i, b in enumerate(bases)}
    perms = set()
    for p in itertools.permutations(range(3)):
        P = np.eye(3)[list(p)]
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                M = P @ np.diag([1.0, float(s1), float(s2)])
                bp = tuple(bk[frozenset(rk[key(M @ rays[r].real)] for r in bas)] for bas in bases)
                perms.add(bp)
    perms = sorted(perms)
    assert len(perms) == 24, len(perms)
    return perms


def orbits_under(subsets, perms):
    seen = set()
    out = []
    for s in subsets:
        ts = tuple(sorted(s))
        if ts in seen:
            continue
        orb = {tuple(sorted(bp[b] for b in ts)) for bp in perms}
        seen |= orb
        out.append((min(orb), len(orb)))
    out.sort()
    return out


def eval_real2_orbit(args):
    tag, idx, orb_size, target, secs, full_if_close = args
    t0 = time.time()
    # First get total minimal ray-set count
    rays, bases = E.load_lib("real2")
    used = sorted({r for b in idx for r in bases[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [rays[r] for r in used]
    sridx = [tuple(rmap[r] for r in bases[b]) for b in idx]
    masks, total = E.compute_minimal_rayset_masks(sridx, max_total=15000)
    used_subset = False
    if masks is None:
        # Sample 1200 minimal ray sets first for fast valid LB
        masks, total, complete = E.sample_minimal_rayset_masks(sridx, 1200, seed=42)
        used_subset = not complete
    MC = E.MinConfig(rvecs, sridx, rset_masks=masks, is_complete=not used_subset)
    MC.total_min_raysets = total
    cone = E.FastCone(MC, G=np.eye(3))

    # Check if dead at I/3 quickly on smallest ray sets
    small_ord = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
    for wi in small_ord[:min(200, MC.nw)]:
        if not cone.in_K(MC.rset_masks[wi]):
            return {
                "tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_size,
                "target": target, "total_min_raysets": total, "nw_tested": MC.nw,
                "subset": used_subset, "status": "dead_at_I",
                "dead_word": list(MC.rep_word(wi)), "sec": round(time.time() - t0, 2),
            }

    # For large complete configs, try fast subset LB first (valid lower bound!)
    if MC.nw > 1500 and not full_if_close:
        sub_idx = small_ord[:350]
        # add spaced diverse words
        step = max(1, (MC.nw - 350) // 250)
        sub_idx += small_ord[350::step][:250]
        sub_masks = [MC.rset_masks[i] for i in sub_idx]
        MCs = E.MinConfig(rvecs, sridx, rset_masks=sub_masks, is_complete=False,
                          precomp_gens=(MC.lines, MC.line_inc))
        cs = E.FastCone(MCs, G=np.eye(3))
        pm_s = MCs.proj_masks(include_type_iii=(MCs.nl <= 120))
        rs = E.run_cg(MCs, cs, init_cols=pm_s, stop_lb=target + 0.02,
                      seconds=min(25.0, secs), max_iter=80, node_budget=25000, multi_col=6)
        if rs["status"] == "dead":
            return {
                "tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_size,
                "target": target, "total_min_raysets": total, "nw_tested": MCs.nw,
                "subset": True, "status": "dead_at_I", "dead_word": rs["dead_word"],
                "sec": round(time.time() - t0, 2),
            }
        if rs["best_lb"] > target + 0.01:
            return {
                "tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_size,
                "target": target, "total_min_raysets": total, "nw_tested": MCs.nw,
                "subset": True, "nl": MC.nl, "nr": MC.nr,
                "status": "excluded_lb", "best_lb": round(rs["best_lb"], 6),
                "lp_restricted": round(rs["lp_restricted"], 6),
                "complete": rs["complete"], "iters": rs["iters"], "nsolve": rs["nsolve"],
                "sec": round(time.time() - t0, 2),
            }

    # Full (or sampled 1200) CG
    pm = MC.proj_masks(include_type_iii=(MC.nl <= 140))
    res = E.run_cg(MC, cone, init_cols=pm, stop_lb=(None if full_if_close else target + 0.02),
                   seconds=secs, max_iter=150, node_budget=40000, multi_col=6)
    cols = res.pop("cols")
    last_mu = res.pop("last_mu", None)
    if res["status"] == "dead":
        return {
            "tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_size,
            "target": target, "total_min_raysets": total, "nw_tested": MC.nw,
            "subset": used_subset, "status": "dead_at_I", "dead_word": res["dead_word"],
            "sec": round(time.time() - t0, 2),
        }
    out = {
        "tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_size,
        "target": target, "total_min_raysets": total, "nw_tested": MC.nw,
        "subset": used_subset, "nl": MC.nl, "nr": MC.nr, "proj_cols": len(pm),
        "status": "excluded_lb" if res["best_lb"] > target + 1e-4 else res["status"],
        "best_lb": round(res["best_lb"], 6),
        "lp_restricted": round(res["lp_restricted"], 6) if res["lp_restricted"] is not None else None,
        "complete": res["complete"], "iters": res["iters"], "nsolve": res["nsolve"],
        "sec": round(time.time() - t0, 2),
    }
    if res["complete"] and res["best_lb"] <= target + 1e-4 and abs(res["best_lb"] - target) < 1e-4:
        supp, tight, top, parts = E.tight_sets_and_splits(MC, cone, last_mu, target)
        out.update({"cs_supp": len(supp), "cs_tight": len(tight), "cs_top": top, "cs_splits": len(parts)})
        if len(parts) == 0:
            out["status"] = "excluded_integrality"
        elif not used_subset:
            ext = E.extend_splits(MC, cone, tight, parts, time_limit=60.0)
            out["split_extend"] = [{k: v for k, v in r.items() if k != "E"} for r in ext]
            if all(r["status"].startswith("killed") for r in ext):
                out["status"] = "excluded_split_extend"
            elif any(r["status"] == "FOUND" for r in ext):
                out["status"] = "CANDIDATE_FOUND"
    return out


def run_positive_controls():
    print("=== 1. POSITIVE CONTROLS ===", flush=True)
    out = {}
    # Control A: Cabello's reversed 9 bases (e57 [1..9])
    t0 = time.time()
    MC_cab = E.MinConfig.from_lib("e57", list(range(1, 10)))
    cone_cab = E.FastCone(MC_cab, G=np.eye(3))
    pm_cab = MC_cab.proj_masks()
    res_cab = E.run_cg(MC_cab, cone_cab, init_cols=pm_cab, stop_lb=None, seconds=60.0, multi_col=1)
    k_proj, _ = milp_min_cover(pm_cab, MC_cab.nw, time_limit=10)
    k_cg, _ = milp_min_cover(res_cab["cols"], MC_cab.nw, time_limit=10)
    supp, tight, top, parts = E.tight_sets_and_splits(MC_cab, cone_cab, res_cab["last_mu"], 4)
    # Also verify exact coverage by Cabello's 5 bases [0, 10, 13, 18, 21] on ALL 3^9 words
    rays_e, bases_e = E.load_lib("e57")
    cab5_rays = [[rays_e[r] for r in bases_e[b]] for b in (0, 10, 13, 18, 21)]
    cab5_masks = []
    for cb in cab5_rays:
        m = MC_cab.ALL
        for v in cb:
            m &= MC_cab.hit_mask_vec(v)
        cab5_masks.append(m)
    union5 = 0
    for m in cab5_masks:
        union5 |= m
    assert union5 == MC_cab.ALL, "Cabello 5 failed to cover Cabello 9!"
    out["cabello_reversed_9"] = {
        "idx": list(range(1, 10)),
        "full_words": 3 ** 9,
        "min_raysets": MC_cab.nw,
        "nl": MC_cab.nl, "nr": MC_cab.nr,
        "proj_cols": len(pm_cab),
        "lp": round(res_cab["lp_restricted"], 8),
        "farley_lb": round(res_cab["best_lb"], 8),
        "complete": res_cab["complete"],
        "k_proj": k_proj, "k_cg": k_cg,
        "cs_supp": len(supp), "cs_tight": len(tight), "cs_top": round(top, 8), "cs_splits_into_4": len(parts),
        "cabello5_covers_all_min_raysets": (union5 == MC_cab.ALL),
        "sec": round(time.time() - t0, 3),
    }
    print("  Cabello 9:", out["cabello_reversed_9"], flush=True)

    # Control B: Reversed real 5x11 game (exact integer check on all 3^9 * 8^2 = 1,259,712 words!)
    t0 = time.time()
    rvecs, irays, sridx, swts, a5_vecs, a5_int = E.load_real5x11_reversed()
    def dot_int(u, v):
        return u[0]*v[0] + u[1]*v[1] + u[2]*v[2]
    # Exact check over minimal ray sets of REAL9 (729) x bob[9] (8) x bob[10] (8) = 46,656
    # AND confirm via direct orthogonal bitmasks that every single one of 3^9 * 8^2 full words is covered!
    ms9, tot9 = E.compute_minimal_rayset_masks(sridx[:9])
    assert tot9 == 729
    # Verify exact surjection on all 3^9 = 19,683 words of REAL9 -> some mask in ms9 is subset
    ms9_by_len = sorted(ms9, key=lambda x: x.bit_count())
    # For each Alice basis ab in a5_int, precompute ray-orthogonality bitmask for each of its 3 vectors
    a5_orth = []
    for ab in a5_int:
        ob = []
        for v in ab:
            bm = 0
            for ri, rv in enumerate(irays):
                if dot_int(v, rv) == 0:
                    bm |= 1 << ri
            ob.append(bm)
        a5_orth.append(tuple(ob))
    # Count covered full words directly: setting sizes [3]*9 + [8, 8]
    # Fast exact enumeration over 3^9 words: if already excluded by one of a5_int on first 9 settings, all 64 extensions are excluded!
    uncov_9 = []
    for w9 in itertools.product(range(3), repeat=9):
        rm9 = 0
        for x, o in enumerate(w9):
            rm9 |= 1 << sridx[x][o]
        if not any((rm9 & o0) and (rm9 & o1) and (rm9 & o2) for o0, o1, o2 in a5_orth):
            uncov_9.append(rm9)
    uncov_11 = 0
    for rm9 in uncov_9:
        for r9 in sridx[9]:
            rm10 = rm9 | (1 << r9)
            for r10 in sridx[10]:
                rm11 = rm10 | (1 << r10)
                if not any((rm11 & o0) and (rm11 & o1) and (rm11 & o2) for o0, o1, o2 in a5_orth):
                    uncov_11 += 1
    assert uncov_11 == 0, f"uncov_11={uncov_11}"
    # Also check how many of the 46,656 minimal ray sets are uncovered by each single Alice setting, and union = 0
    uncov_ms9 = [rm for rm in ms9 if not any((rm & o0) and (rm & o1) and (rm & o2) for o0, o1, o2 in a5_orth)]
    # Test if ANY 4 of the 5 Alice bases suffice (negative check)
    four_of_five = {}
    for drop in range(5):
        sub_a = [a5_orth[i] for i in range(5) if i != drop]
        cnt = 0
        for rm9 in ms9:
            if any((rm9 & o0) and (rm9 & o1) and (rm9 & o2) for o0, o1, o2 in sub_a):
                continue
            for r9 in sridx[9]:
                rm10 = rm9 | (1 << r9)
                for r10 in sridx[10]:
                    rm11 = rm10 | (1 << r10)
                    if not any((rm11 & o0) and (rm11 & o1) and (rm11 & o2) for o0, o1, o2 in sub_a):
                        cnt += 1
        four_of_five[f"drop_{drop}"] = cnt
    out["real5x11_reversed"] = {
        "note": "9 projective bases (REAL9) + 2 eight-outcome POVMs from followup/real-analogue-game.json",
        "setting_outcomes": [len(s) for s in sridx],
        "distinct_rays": len(irays),
        "full_words": (3 ** 9) * (8 ** 2),
        "min_raysets": 729 * 64,
        "full_words_uncov_by_alice5_after_9_bases": len(uncov_9),
        "min_raysets_uncov_by_alice5_after_9_bases": len(uncov_ms9),
        "full_words_uncov_by_alice5_all_11": uncov_11,
        "min_raysets_uncov_dropping_one_alice_basis": four_of_five,
        "sec": round(time.time() - t0, 3),
    }
    print("  Real 5x11 reversed:", out["real5x11_reversed"], flush=True)
    return out


def analyze_reversed_real5x11():
    print("\n=== 2A. REVERSED REAL 5x11 (9 PROJ + 2 EIGHT-OUTCOME POVMs) VS T(11)=4 ===", flush=True)
    t0 = time.time()
    rvecs, irays, sridx, swts, a5_vecs, a5_int = E.load_real5x11_reversed()
    # Precompute ALL special lines of the 37 distinct rays (using exact int cross products!)
    def cross_int(a, b):
        return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
    def dot_int(a, b):
        return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
    line_int = []
    l2i = {}
    for i in range(len(irays)):
        for j in range(i + 1, len(irays)):
            c = cross_int(irays[i], irays[j])
            if c == (0, 0, 0):
                continue
            cc = E.canon_int_vec(c)
            if cc not in l2i:
                l2i[cc] = len(line_int)
                line_int.append(cc)
    line_vecs = [E.normalize(np.array(v, dtype=complex)) for v in line_int]
    line_inc = []
    for lv in line_int:
        bm = 0
        for r, rv in enumerate(irays):
            if dot_int(lv, rv) == 0:
                bm |= 1 << r
        line_inc.append(bm)
    print(f"  37 distinct rays, {len(line_int)} exact special lines (computed in {time.time()-t0:.2f}s)", flush=True)

    # Which minimal ray sets of REAL9 are hardest? Look at uncov_ms9 (NOT covered by Alice5 on REAL9)
    # and also check a 500-word and 1200-word subset built from REAL9 dual support + uncov_ms9 + random!
    ms9, _ = E.compute_minimal_rayset_masks(sridx[:9])
    a5_orth = []
    for ab in a5_int:
        a5_orth.append(tuple(sum((1 << ri) for ri, rv in enumerate(irays) if dot_int(v, rv) == 0) for v in ab))

    # First check REAL9's 24 size-5, 192 size-7, 1 size-3 minimal ray sets paired with bob[9]x[10]!
    small9 = [rm for rm in ms9 if rm.bit_count() <= 5]  # 25 masks (1 of size 3, 24 of size 5)
    print(f"  REAL9 small masks (|R|<=5): {len(small9)} -> x64 = {len(small9)*64} masks in 11-setting", flush=True)
    # Compute 11-setting words uncovered by each drop_k of Alice5 (those MUST pin any 4-setting cover if near Alice5!)
    # Even better: test CG at G = I/3 on:
    # (a) The 1,600 masks from small9 x bob[9] x bob[10], plus 192 size-7 sampled!
    rng = np.random.default_rng(7)
    sub_masks = []
    seen = set()
    # Include all 1*64 size-(3+2)=5 masks and all 24*16 sampled size-(5+2)=7 masks
    for rm in ms9:
        if rm.bit_count() == 3:
            for r9 in sridx[9]:
                for r10 in sridx[10]:
                    m = rm | (1 << r9) | (1 << r10)
                    if m not in seen: seen.add(m); sub_masks.append(m)
    # Also take REAL9 masks uncovered by 4 of 5 Alice bases!
    for drop in range(5):
        sub_a = [a5_orth[i] for i in range(5) if i != drop]
        added_d = 0
        for rm9 in ms9:
            if any((rm9 & o0) and (rm9 & o1) and (rm9 & o2) for o0, o1, o2 in sub_a):
                continue
            for r9 in sridx[9]:
                rm10 = rm9 | (1 << r9)
                for r10 in sridx[10]:
                    rm11 = rm10 | (1 << r10)
                    if not any((rm11 & o0) and (rm11 & o1) and (rm11 & o2) for o0, o1, o2 in sub_a):
                        if rm11 not in seen:
                            seen.add(rm11); sub_masks.append(rm11); added_d += 1
                            if added_d >= 80: break
                if added_d >= 80: break
            if added_d >= 80: break
    # Also add random from small9 x bob9 x bob10 up to 500
    all_s9 = [rm | (1 << r9) | (1 << r10) for rm in small9 for r9 in sridx[9] for r10 in sridx[10]]
    rng.shuffle(all_s9)
    for m in all_s9:
        if len(sub_masks) >= 500: break
        if m not in seen: seen.add(m); sub_masks.append(m)
    print(f"  Testing subset of {len(sub_masks)} minimal ray sets (out of 46,656)...", flush=True)
    MC_sub = E.MinConfig(rvecs, sridx, rset_masks=sub_masks, is_complete=False,
                         precomp_gens=(line_vecs, line_inc))
    cone_sub = E.FastCone(MC_sub, G=np.eye(3))
    # Seed with the 5 Alice bases + special-line type (i)/(ii) projective masks
    seeds = []
    for ab in a5_vecs:
        mk = MC_sub.ALL
        for v in ab:
            mk &= MC_sub.hit_mask_vec(v)
        seeds.append(mk)
    seeds += MC_sub.proj_masks(include_type_iii=False)
    seeds = maximal_masks(seeds)
    print(f"  Seeded with {len(seeds)} projective columns (incl. Alice 5). Running CG...", flush=True)
    res_sub = E.run_cg(MC_sub, cone_sub, init_cols=seeds, stop_lb=None, seconds=60.0,
                       max_iter=120, node_budget=30000, multi_col=6)
    print(f"  Reversed real 5x11 (500-word sub): status={res_sub['status']} lp={res_sub['lp_restricted']:.6f} best_lb={res_sub['best_lb']:.6f} complete={res_sub['complete']} iters={res_sub['iters']} nsolve={res_sub['nsolve']} t={res_sub['time']}s", flush=True)

    # Probe W of the reversed real 5x11 game! (Check on small9 x bob9 x bob10 = 1600 words, then verify against ALL 46,656!)
    all_46k = [rm | (1 << r9) | (1 << r10) for rm in ms9 for r9 in sridx[9] for r10 in sridx[10]]
    MC_all = E.MinConfig(rvecs, sridx, rset_masks=all_46k, is_complete=True,
                         precomp_gens=(line_vecs, line_inc))
    tW = time.time()
    w_info_r = E.map_W_supports(MC_all, check_imag=False)
    print(f"  Reversed real 5x11 W (real sym supports, {time.time()-tW:.1f}s): n_active={w_info_r.get('n_active')} supports={ {k: round(v, 5) for k, v in w_info_r['supports'].items()} }", flush=True)

    # Also test CG on reversed real 5x11 at a few non-maximal G in W (with filter_seeds=True!)
    state_results = []
    cand_G = []
    for name, Gext in w_info_r["samples"][:6]:
        # shrink slightly toward I/3 (0.8 * Gext + 0.2 * I/3) and also test exact extreme Gext
        for alpha in (1.0, 0.5):
            G = alpha * Gext + (1.0 - alpha) * (np.eye(3) / 3.0)
            G = (G + G.conj().T) / 2.0
            G /= np.trace(G).real
            if np.linalg.norm(G - np.eye(3)/3.0) < 1e-4:
                continue
            cand_G.append((f"{name}_a{alpha}", G))
    # dedupe cand_G
    uniq_G = []
    for nm, G in cand_G:
        if all(np.linalg.norm(G - G2) > 1e-3 for _, G2 in uniq_G):
            uniq_G.append((nm, G))
    for nm, G in uniq_G[:6]:
        inW, dead_i = E.check_in_W(MC_all, G)
        if not inW:
            state_results.append({"name": nm, "in_W": False, "dead_i": dead_i})
            continue
        cG = E.FastCone(MC_sub, G=G)
        rG = E.run_cg(MC_sub, cG, init_cols=seeds, filter_seeds=True, stop_lb=4.05,
                      seconds=20.0, max_iter=60, node_budget=15000, multi_col=6)
        ev = sorted(np.linalg.eigvalsh(G.real).tolist(), reverse=True)
        sr = {
            "name": nm, "in_W": True, "eig": [round(x, 5) for x in ev],
            "G_diag": [round(float(G[i, i].real), 5) for i in range(3)],
            "G_off": [round(float(G[0, 1].real), 5), round(float(G[0, 2].real), 5), round(float(G[1, 2].real), 5)],
            "n_seeds_feasible": rG["n_seeds_feasible"],
            "best_lb": round(rG["best_lb"], 6),
            "lp_restricted": round(rG["lp_restricted"], 6) if rG["lp_restricted"] is not None else None,
            "status": rG["status"], "iters": rG["iters"], "t": rG["time"],
        }
        state_results.append(sr)
        print("  State sample:", sr, flush=True)

    return {
        "n_rays": len(irays), "n_lines": len(line_int), "total_min_raysets": len(all_46k),
        "sub_nw": MC_sub.nw,
        "at_I": {k: v for k, v in res_sub.items() if k not in ("cols", "last_mu")},
        "best_mu_words": [
            {"word": list(MC_sub.rep_word(wi)), "w": wt}
            for wi, wt in (res_sub["best_mu"]["supp"] if res_sub.get("best_mu") else [])
        ],
        "W_real_supports": {k: round(v, 6) for k, v in w_info_r["supports"].items()},
        "W_active_count": w_info_r["n_active"],
        "state_samples": state_results,
    }


def main():
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    ctrl = run_positive_controls()
    with open(os.path.join(HERE, "results", "positive_controls.json"), "w") as f:
        json.dump(ctrl, f, indent=2)

    rev11 = analyze_reversed_real5x11()
    with open(os.path.join(HERE, "results", "real5x11_reversed.json"), "w") as f:
        json.dump(rev11, f, indent=2)

    # Also map W of REAL9 and REAL9+[0] (both real supports and check_imag!)
    print("\n=== 2B. W PROBES FOR REAL9 AND REAL9+[0] ===", flush=True)
    w_real = {}
    for label, idx in [("REAL9", REAL9), ("REAL9+[0]", REAL10_0)]:
        mc = E.MinConfig.from_lib("real2", idx)
        wr = E.map_W_supports(mc, check_imag=True)
        w_real[label] = {
            "idx": idx, "nw": mc.nw, "n_active": wr["n_active"],
            "supports": {k: round(v, 6) for k, v in wr["supports"].items()},
        }
        print(f"  {label}: nw={mc.nw} active={wr['n_active']} supports={w_real[label]['supports']}", flush=True)
    with open(os.path.join(HERE, "results", "real9_w.json"), "w") as f:
        json.dump(w_real, f, indent=2)

    # 2C. Enumerate O(3,Z) orbits for real2 extensions & subsets
    print("\n=== 2C. REAL2 SUBSETS & EXTENSIONS (O(3,Z) ORBITS) ===", flush=True)
    perms = o3z_basis_perms_real2()
    others_from_9 = [b for b in range(26) if b not in REAL9]
    others_from_10 = [b for b in range(26) if b not in REAL10_0]

    o_sub8 = orbits_under([list(c) for c in itertools.combinations(REAL9, 8)], perms)
    o_real9 = [(tuple(sorted(REAL9)), 1)]
    o_ext10 = orbits_under([REAL9 + [b] for b in others_from_9], perms)
    o_ext11_from9 = orbits_under([REAL9 + list(c) for c in itertools.combinations(others_from_9, 2)], perms)
    # All 11-basis configs containing [0] + 8 of REAL9 + 2 outside REAL9+[0]
    sub8_of_9 = [list(c) for c in itertools.combinations(REAL9, 8)]
    ext11_0_8 = [([0] + s8 + list(c)) for s8 in sub8_of_9 for c in itertools.combinations(others_from_10, 2)]
    o_ext11_0_8 = orbits_under(ext11_0_8, perms)

    # High-incidence Peres/CK 8..11-basis configs inside real2
    # [0, 1, 4, 7] + subsets of PERES12 (note bases 1,4,7 each share 2 rays with PERES12!)
    ck_jobs = [
        ("ck_m8_0147_4p", (0, 1, 4, 7, 8, 9, 10, 11), 1, 5),
        ("ck_m8_0147_4psym", (0, 1, 4, 7, 8, 10, 14, 18), 1, 5),
        ("ck_m9_147_6p", (1, 4, 7, 8, 9, 14, 15, 18, 19), 1, 4),
        ("ck_m10_0147_6p", (0, 1, 4, 7, 8, 9, 14, 15, 18, 19), 1, 4),
        ("ck_m10_147_7p", (1, 4, 7, 8, 9, 10, 14, 15, 18, 19), 1, 4),
        ("ck_m11_0147_7p", (0, 1, 4, 7, 8, 9, 10, 14, 15, 18, 19), 1, 4),
        ("ck_m11_11p", tuple(PERES12[:11]), 1, 4),
        ("ck_m11_rot4_7", (0, 1, 4, 7, 8, 14, 18, 22, 23, 24, 25), 1, 4),
        ("ck_m10_rot4_6", (0, 1, 2, 4, 5, 7, 22, 23, 24, 25), 1, 4),
        ("ck_m11_rot4_0123456", (0, 1, 2, 3, 4, 5, 6, 22, 23, 24, 25), 1, 4),
    ]

    print(f"  Orbits: REAL9_sub8={len(o_sub8)} (sum={sum(s for _,s in o_sub8)}), "
          f"REAL9={len(o_real9)}, REAL9+1={len(o_ext10)} (sum={sum(s for _,s in o_ext10)}), "
          f"REAL9+2={len(o_ext11_from9)} (sum={sum(s for _,s in o_ext11_from9)}), "
          f"0+8ofREAL9+2={len(o_ext11_0_8)} (sum={sum(s for _,s in o_ext11_0_8)})", flush=True)

    jobs = []
    for idx, sz in o_sub8:
        jobs.append(("real9_sub8", idx, sz, 5, 45.0, False))
    for idx, sz in o_real9:
        jobs.append(("real9", idx, sz, 4, 45.0, True))
    for idx, sz in o_ext10:
        jobs.append(("real9_ext10", idx, sz, 4, 45.0, False))
    for idx, sz in o_ext11_from9:
        jobs.append(("real9_ext11", idx, sz, 4, 60.0, False))
    for idx, sz in o_ext11_0_8:
        jobs.append(("real10_sub9_ext11", idx, sz, 4, 40.0, False))
    for tag, idx, sz, tgt in ck_jobs:
        jobs.append((tag, idx, sz, tgt, 45.0, False))

    print(f"  Running {len(jobs)} real2 orbit jobs with 6 workers...", flush=True)
    out_path = os.path.join(HERE, "results", "real2_orbits.jsonl")
    recs = []
    with open(out_path, "w") as out, Pool(6) as pool:
        for r in pool.imap_unordered(eval_real2_orbit, jobs):
            recs.append(r)
            out.write(json.dumps(r) + "\n")
            out.flush()
            if r["tag"] in ("real9_sub8", "real9", "real9_ext10", "real9_ext11") or r["status"] not in ("excluded_lb", "dead_at_I"):
                print(f"  [{r['tag']}] idx={r['idx']} sz={r['orbit_size']} status={r['status']} lb={r.get('best_lb')} t={r['sec']}s", flush=True)
    # Summary by tag
    from collections import Counter
    by_tag = {}
    for r in recs:
        by_tag.setdefault(r["tag"], Counter())[r["status"]] += 1
    print("\n=== REAL2 SUMMARY BY TAG ===", flush=True)
    for t, c in sorted(by_tag.items()):
        sub = [r for r in recs if r["tag"] == t]
        lbs = [r["best_lb"] for r in sub if r.get("best_lb") is not None]
        print(f"  {t:22s}: {dict(c)}  orbits={len(sub)}  configs={sum(r['orbit_size'] for r in sub)}  min_lb={min(lbs) if lbs else None}", flush=True)


if __name__ == "__main__":
    main()
