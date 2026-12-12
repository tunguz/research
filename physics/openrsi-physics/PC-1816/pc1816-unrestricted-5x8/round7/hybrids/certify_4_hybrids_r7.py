#!/usr/bin/env python3
"""Round 7 dedicated exact Z[sqrt(-3)] all-state certifier for the FINAL 4
remaining E57 + Titov-12 hybrid orbits (114 configs):
  1. cab5_plus_2T: bases=[0,10,13,18,21], titov=[6,9],         sz=27, m=7,  K=6
  2. cab5_plus_5T: bases=[0,10,13,18,21], titov=[0,1,2,6,9],   sz=27, m=10, K=4
  3. cab5_plus_6T: bases=[0,10,13,18,21], titov=[0,1,2,6,7,8], sz=6,  m=11, K=4
  4. cab5_plus_6T: bases=[0,10,13,18,21], titov=[0,1,2,6,7,9], sz=54, m=11, K=4

Upgrades over Round 6 driver (`round6/lib8to11/certify_engine_r6.py`, imported read-only):
  - Multi-restart minimum-node local refutation core seeding (`RK.refute_kpart` x 5)
    + Round 5 `S_words` witness seeding where available + fast (K+1)-clique detection.
  - Exact curved-W emptiness test (`joint_certify_bins_curved_W((), g_stack)`) inside
    every G-split subbox to instantly prune curved corners as 1-node empty-mask P leaves.
  - Strictly verified G-split witnesses (separates outside-W points via curved-W before
    emitting any G-split `["G", L_z9, left, right]`, avoiding spurious splits!).
  - Clean iterative / recursive multi-level tautological Hermitian halfspace splitting
    (supports depth >= 2 up to `--max-gd`, with automatic unreferenced-split collapse).
  - Resumable atomic sharding (`<= 8.8 MiB` compressed per shard, strictly `<= 10 MiB`).
"""
import argparse
import glob
import gzip
import json
import os
import sys
import time
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R7 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R7))
R6 = os.path.join(ROOT, "round6", "lib8to11")
R5 = os.path.join(ROOT, "round5", "lib8to11")
R4 = os.path.join(ROOT, "round4", "lib8to11")
for _p in (R6, R5, R4):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import certify_engine_r6 as R6E  # noqa: E402
import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import sweep_e57_tier23_fast as T23  # noqa: E402
import certify_e57_worker as W  # noqa: E402

TARGETS = [
    ("cab5_plus_2T", [0, 10, 13, 18, 21], [6, 9], 27, 7, 6),
    ("cab5_plus_5T", [0, 10, 13, 18, 21], [0, 1, 2, 6, 9], 27, 10, 4),
    ("cab5_plus_6T", [0, 10, 13, 18, 21], [0, 1, 2, 6, 7, 8], 6, 11, 4),
    ("cab5_plus_6T", [0, 10, 13, 18, 21], [0, 1, 2, 6, 7, 9], 54, 11, 4),
]

# Non-degenerate traceless-skew Voronoi F vectors to maximize symmetry cutting
VORONOI_CANDS = [
    list(T23.DEFAULT_VORONOI_F),
    [17, 5, -22, 13, 7, -11, 19, 3, -9],
    [29, -11, -18, -7, 13, 17, -5, 23, 11],
]


def best_seed_at_G(ctx, G_c, extra_wis=(), seed=0, n_restarts=4, try_clique=True):
    """Find either a local (K+1)-clique or the smallest-node K-partition core S at G_c."""
    MC = ctx.MC; K = ctx.K
    cone = E.FastCone(MC, G=G_c * 3.0, force_complex=True)
    rng = np.random.default_rng(seed)
    top_n = min(MC.nw, 1400)
    hp = list(ctx.hard_order[:80])
    if try_clique:
        if len(extra_wis) == K + 1 and all(
            not cone.feasible(ctx.eligs[extra_wis[i]] & ctx.eligs[extra_wis[j]])
            for i in range(K + 1) for j in range(i + 1, K + 1)
        ):
            return list(extra_wis), list(extra_wis)
        cl = E.find_clique(MC, cone, hp[:60], K + 1, budget=3500)
        if len(cl) == K + 1:
            return list(cl[:K + 1]), list(cl[:K + 1])
    else:
        cl = []

    best_S = None; best_key = (999999, 999999)
    # Try extra_wis (e.g. R5 S_words) directly first!
    if extra_wis:
        ok, S_ref, nd = RK.refute_kpart(MC, cone, K=K, seed_wis=list(extra_wis[:K + 6]),
                                        max_steps=30, node_cap=8000, time_cap=0.9)
        if ok and S_ref:
            best_S = list(S_ref); best_key = (nd, len(S_ref))

    for ri in range(n_restarts):
        if ri == 0:
            sw = list(cl) + [w for w in hp if w not in cl][:K + 3]
        else:
            perm = rng.choice(top_n, size=min(K + 5, top_n), replace=False)
            sw = [int(ctx.hard_order[i]) for i in perm]
        ok, S_ref, nd = RK.refute_kpart(MC, cone, K=K, seed_wis=sw,
                                        max_steps=34, node_cap=9000, time_cap=0.7)
        if ok and S_ref:
            ky = (nd, len(S_ref))
            if ky < best_key:
                best_key = ky; best_S = list(S_ref)
                if nd <= 10 and len(S_ref) <= K + 6:
                    break
    if best_S is None:
        best_S = list(dict.fromkeys(list(cl) + list(extra_wis[:8]) + hp[:K + 4]))
    return list(cl), best_S


def solve_box_r7(ctx, g_stack, extra_wis, depth, max_gd, max_gl, local_ncap,
                 local_sec, deadline, stats, seed=0, ref_G_hint=None,
                 parent_cl=(), parent_S=(), label="",
                 early_s=10, early_d=0.04, prefer_widest=False):
    if time.time() > deadline or stats["leaves"] >= max_gl:
        return None, None
    K = ctx.K; MC = ctx.MC; eligs = ctx.eligs

    # Step 1: Check linear emptiness & compute Chebyshev center G_c of current box
    G_c = None
    for _ in range(3 if depth == 0 else 2):
        if time.time() > deadline:
            return None, None
        _, his, _, _ = ctx.active_cut_bundle(g_stack, max_wcuts=120)
        st_b, tval, G_try = R6E.chebyshev_center_box(his)
        if st_b == "infeas" or (st_b == "ok" and tval < -1e-7):
            ew, pnd = ctx.check_box_empty_exact(g_stack)
            if ew is not None or pnd is not None:
                stats["empty_leaves"] += 1; stats["leaves"] += 1
                return ew, pnd
            if G_try is None:
                return None, None
        if G_try is None:
            break
        mev = float(np.linalg.eigvalsh(G_try)[0])
        if mev < -1e-7:
            ew, pnd = ctx.check_box_empty_exact(g_stack)
            if ew is not None or pnd is not None:
                stats["empty_leaves"] += 1; stats["leaves"] += 1
                return ew, pnd
            return None, None
        if mev < 0:
            G_try = G_try + (-mev + 1e-9) * np.eye(3)
            G_try /= np.trace(G_try).real
        got = ctx.separate_G(G_try, max_add=4, max_cuts=320, max_scan=(300 if depth == 0 else 160))
        G_c = G_try
        if got == 0:
            break

    # Step 1b: For G-split subboxes (depth >= 1), test exact CURVED-W emptiness (`bins = ()`)!
    # Instantly prunes curved boundary corners outside W(MC) with a single empty-mask P leaf!
    if depth >= 1 and g_stack:
        jf, jG, jpnd, _, _ = ctx.joint_certify_bins_curved_W(
            (), g_stack, max_rounds=3, max_w_act=180,
            need_cert=True, fast_scan=32, deadline=deadline,
        )
        if jf is False and jpnd is not None:
            stats["empty_leaves"] += 1; stats["leaves"] += 1
            return None, jpnd
        if jf is True and jG is not None:
            G_c = jG

    # Reuse parent's seed if ref_G_hint lies in this child box
    reuse_parent = False
    if ref_G_hint is not None and (parent_S or parent_cl):
        _, _, cf_chk, _ = ctx.active_cut_bundle(g_stack, max_wcuts=9999)
        if len(cf_chk) == 0 or float(np.min(cf_chk @ E.hvec9(ref_G_hint))) >= -1e-7:
            G_c = ref_G_hint
            reuse_parent = True
    if G_c is None:
        G_c = ref_G_hint if ref_G_hint is not None else (np.eye(3) / 3.0)

    # Step 2: Multi-restart minimum-node seeding at G_c (plus I/3 at root if inside box)
    if reuse_parent:
        cl, S_seed = list(parent_cl), list(parent_S)
    else:
        cl, S_seed = best_seed_at_G(ctx, G_c, extra_wis=extra_wis,
                                    seed=seed + depth * 131 + stats["g_splits"] * 17,
                                    n_restarts=(5 if depth <= 1 else 3), try_clique=True)
        if depth == 0 and len(cl) < K + 1:
            i3 = np.eye(3) / 3.0
            _, _, cf_i3, _ = ctx.active_cut_bundle(g_stack, max_wcuts=9999)
            if len(cf_i3) == 0 or float(np.min(cf_i3 @ E.hvec9(i3))) >= -1e-7:
                cl_i, Si = best_seed_at_G(ctx, i3, extra_wis=extra_wis, seed=seed + 999,
                                          n_restarts=5, try_clique=True)
                if len(cl_i) == K + 1:
                    cl, S_seed, G_c = cl_i, Si, i3
                elif Si and len(Si) <= len(S_seed) + 3:
                    S_seed = list(Si); G_c = i3

    split_witness = None
    # Step 3: Try zero-branching local (K+1)-clique first!
    if len(cl) == K + 1:
        box_cache = {}
        cut_state = ctx.active_cut_bundle(g_stack, max_wcuts=135)
        ok_cl = True; pair_pnds = {}; best_d = 0.0
        for i in range(K + 1):
            for j in range(i + 1, K + 1):
                pmk = eligs[cl[i]] & eligs[cl[j]]
                f, Gp, pnd = ctx.solve_tuple_in_box((pmk,), g_stack, cut_state, need_cert=False, box_cache=box_cache)
                if f:
                    jf, jG, jpnd, _, _ = ctx.joint_certify_bins_curved_W(
                        (pmk,), g_stack, max_rounds=4, max_w_act=175,
                        expand_masks=(depth > 0), need_cert=False, fast_scan=28, deadline=deadline,
                    )
                    if jf is False:
                        pair_pnds[(i, j)] = "CURV"
                    else:
                        ok_cl = False
                        cand_g = jG if jG is not None else Gp
                        if cand_g is not None:
                            dd = float(np.linalg.norm(cand_g - G_c, "fro"))
                            if dd > best_d:
                                best_d = dd; split_witness = cand_g
                        break
                else:
                    pair_pnds[(i, j)] = "LIN"
            if not ok_cl:
                break
        if ok_cl:
            rounded = {}; all_r = True
            for i in range(K + 1):
                for j in range(i + 1, K + 1):
                    pmk = eligs[cl[i]] & eligs[cl[j]]
                    f, _, pnd = ctx.solve_tuple_in_box((pmk,), g_stack, cut_state, need_cert=True,
                                                       expand_masks=(depth > 0))
                    if f or pnd is None:
                        jf, _, jpnd, _, _ = ctx.joint_certify_bins_curved_W(
                            (pmk,), g_stack, max_rounds=2, max_w_act=185,
                            expand_masks=(depth > 0), need_cert=True, fast_scan=0, deadline=deadline + 15.0,
                        )
                        if jf is False and jpnd is not None:
                            pnd = jpnd
                        else:
                            all_r = False; break
                    rounded[(i, j)] = pnd
                if not all_r:
                    break
            if all_r:
                stats["clique_leaves"] += 1; stats["leaves"] += 1
                if depth == 0:
                    return ("ROOT_CLIQUE", cl, rounded), None
                return None, R6E._build_clique_B_tree(ctx, cl, rounded, K)

    # Step 4: Fast local B/F/P tree with inline curved-W pruning
    S = list(dict.fromkeys(S_seed))[:30]
    Sset = set(S)
    max_s_add = 24 if depth == 0 else (18 if depth <= 2 else 12)
    s_added = 0
    cand_pool = (ctx.hard_order if MC.nw <= 3000
                 else list(dict.fromkeys(ctx.hard_order[:1600] + ctx.hard_order[1600::max(1, (MC.nw - 1600) // 1400)])))
    cut_state = ctx.active_cut_bundle(g_stack, max_wcuts=160)
    box_cones = R6E._filter_box_cones(ctx, cut_state)
    box_cache = {}; box_sub_prunes = []; curved_cache = {}
    box_ncap = local_ncap if (depth == 0 or depth >= max_gd) else max(2500, int(local_ncap * (0.88 ** min(depth, 3))))
    if depth >= max_gd:
        ldead = deadline
    else:
        sec_here = local_sec * (1.8 if depth == 0 else 1.0)
        ldead = min(deadline, time.time() + sec_here)

    last_G_sat = None
    for step in range(44):
        if time.time() > ldead:
            break
        tg, a1, a2, nd = R6E._solve_box_dfs(
            ctx, S, g_stack, cut_state, box_cones, box_cache,
            box_ncap, ldead, box_sub_prunes=box_sub_prunes,
            curved_cache=curved_cache, use_inline_curved=True,
        )
        stats["dfs_nodes"] += nd
        if tg in ("P", "P_CURV", "F", "B"):
            node = R6E._round_skeleton(
                ctx, (tg, a1, a2), g_stack, cut_state, box_cache,
                box_sub_prunes=box_sub_prunes, deadline=deadline + 25.0,
            )
            if node is not None:
                stats["tree_leaves"] += 1; stats["leaves"] += 1
                if stats["leaves"] % 4 == 0 or depth == 0:
                    print(f"    [{label}] LEAF #{stats['leaves']} closed at depth={depth} "
                          f"(|S|={len(S)}, dfs={nd}, cuts={len(ctx.word_cuts)}, w_act={len(ctx.w_act)}, "
                          f"t={time.time()-stats['t0']:.1f}s)", flush=True)
                return None, node
            break
        if tg == "AB":
            break
        lbins, gw = a1, a2
        # Separate gw against true W(MC) so we ONLY split on genuine W witnesses!
        if gw is not None and len(ctx.w_act) < 200:
            gv_w = E.hvec9(gw)
            near_wit = any(float(np.linalg.norm(gv_w - oh)) < 1e-4 for oh, _ in ctx.w_witnesses)
            if not near_wit:
                cone_f = E.FastCone(MC, G=gw, tol=1e-9, force_complex=True)
                scan_n = min(MC.nw, 140 if (step % 3 != 2) else 450)
                p0 = ctx._scan_pos % MC.nw
                sl = (ctx.small_order[p0:p0 + scan_n] if p0 + scan_n <= MC.nw
                      else ctx.small_order[p0:] + ctx.small_order[:(p0 + scan_n) - MC.nw])
                ctx._scan_pos = (p0 + scan_n) % MC.nw
                wa_add = 0
                for wi in sl:
                    if wi not in ctx._w_act_set and not cone_f.in_K(MC.rset_masks[wi]):
                        ctx.add_w_act(wi); wa_add += 1
                        if wa_add >= 5 or len(ctx.w_act) >= 200:
                            break
                if wa_add > 0:
                    continue
        if gw is not None:
            last_G_sat = gw
            dist = float(np.linalg.norm(gw - G_c, "fro"))
            if dist > 0.012 and (split_witness is None or dist > float(np.linalg.norm(split_witness - G_c, "fro"))):
                split_witness = gw
            # Split early once box has a genuine distant witness and tree starts growing!
            if depth < max_gd and dist > early_d and (nd > box_ncap * 0.45 or s_added >= early_s):
                break
        if s_added >= max_s_add or len(S) >= 52:
            break
        lG = gw if gw is not None else G_c
        cands = sorted(
            (wi for wi in cand_pool if wi not in Sset),
            key=lambda wi: (max((b & eligs[wi]).bit_count() for b in lbins),
                            sum((b & eligs[wi]).bit_count() for b in lbins)),
        )[:36]
        cg = E.FastCone(MC, G=lG * 3.0, force_complex=True)
        bwi = None; bsc = (999, 999999)
        for wi in cands:
            ew = eligs[wi]; okb = 0; tp = 0
            for b in lbins:
                it = b & ew
                if it and cg.feasible(it):
                    okb += 1; tp += it.bit_count()
            if (okb, tp) < bsc:
                bsc = (okb, tp); bwi = wi
                if okb == 0:
                    break
        if bwi is None:
            break
        S.insert(0, bwi); Sset.add(bwi); s_added += 1

    # Step 5: Exact tautological Hermitian halfspace split `["G", L_z9, left, right]`
    if depth >= max_gd or time.time() > deadline or stats["leaves"] >= max_gl:
        return None, None

    L_z9 = None
    G_pos_hint = None; G_neg_hint = G_c
    cand_w = split_witness if split_witness is not None else last_G_sat
    if prefer_widest and (depth % 2 == 1):
        _, his, _, _ = ctx.active_cut_bundle(g_stack, max_wcuts=120)
        spn, g_lo, g_hi = R6E.widest_pair_in_box(his)
        if g_lo is not None and g_hi is not None and spn > 0.01:
            L_z9 = R6E.make_bisect_L_z9(g_lo, g_hi)
            G_neg_hint = None; G_pos_hint = None
    if L_z9 is None and cand_w is not None and float(np.linalg.norm(cand_w - G_c, "fro")) > 0.004:
        L_z9 = R6E.make_bisect_L_z9(G_c, cand_w)
        G_pos_hint = cand_w
    if L_z9 is None:
        _, his, _, _ = ctx.active_cut_bundle(g_stack, max_wcuts=120)
        spn, g_lo, g_hi = R6E.widest_pair_in_box(his)
        if g_lo is not None and g_hi is not None and spn > 1e-6:
            L_z9 = R6E.make_bisect_L_z9(g_lo, g_hi)
            G_neg_hint = None; G_pos_hint = None
    if L_z9 is None:
        return None, None

    neg_L = [-x for x in L_z9]
    stats["g_splits"] += 1
    stats["max_g_depth"] = max(stats["max_g_depth"], depth + 1)
    if depth <= 2:
        print(f"    [{label}] G-SPLIT #{stats['g_splits']} at depth={depth} "
              f"(|d|={float(np.linalg.norm(cand_w-G_c,'fro')) if cand_w is not None else -1:.4f}, "
              f"leaves={stats['leaves']}, t={time.time()-stats['t0']:.1f}s)", flush=True)

    # Solve RIGHT (-L, contains G_c) first
    _, r_node = solve_box_r7(
        ctx, g_stack + (neg_L,), extra_wis, depth + 1, max_gd, max_gl, local_ncap,
        local_sec, deadline, stats, seed=seed + 31, ref_G_hint=G_neg_hint,
        parent_cl=(cl if G_neg_hint is not None else ()),
        parent_S=(S_seed if G_neg_hint is not None else ()), label=label,
        early_s=early_s, early_d=early_d, prefer_widest=prefer_widest,
    )
    if r_node is None:
        return None, None
    if not R6E._uses_g_depth(r_node, depth):
        stats["collapsed"] += 1
        return None, R6E._shift_g_depths_down(r_node, depth)

    # Solve LEFT (+L, contains G_sat)
    _, l_node = solve_box_r7(
        ctx, g_stack + (L_z9,), (), depth + 1, max_gd, max_gl, local_ncap,
        local_sec, deadline, stats, seed=seed + 67, ref_G_hint=G_pos_hint,
        label=label, early_s=early_s, early_d=early_d, prefer_widest=prefer_widest,
    )
    if l_node is None:
        return None, None
    if not R6E._uses_g_depth(l_node, depth):
        stats["collapsed"] += 1
        return None, R6E._shift_g_depths_down(l_node, depth)

    return None, ["G", L_z9, l_node, r_node]


def _worker(args):
    (tag, bt, tt, sz, m, K, extra_words, w_bud, t_bud, ncap, lsec, max_gd, max_gl,
     vor_idx, seed, arm, early_s, early_d, prefer_widest) = args
    assert len(bt) + len(tt) == m and K == 44 // m
    label = f"{tag}_{''.join(map(str, tt))}:{arm}"
    t0 = time.time()
    G57 = C.GlobalE57()
    sgr = [G57.bases[b] for b in bt] + [G57.titov_povms[t] for t in tt]
    MC, used, loc_lines, extra_wis = W.build_setting_mc(
        G57, sgr, n_pool=2400, max_exact=15000, seed=seed, extra_words=extra_words,
    )
    cw, init_cuts, bwis, ref_G, max_span = R6E.build_tight_W_cuts_r6(
        G57, sgr, MC, w_budget=w_bud, max_cuts=155, max_active=175, n_rand_harvest=30, seed=seed + 2027,
    )
    if cw is not None:
        return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K,
                 "tier": "empty_W", "n_cuts": len(cw["cuts"]), "sec": round(time.time() - t0, 3)},
                {"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": cw})

    # Pick Voronoi F minimizing LP outer span among VORONOI_CANDS (or specified index)
    F_hi = VORONOI_CANDS[vor_idx % len(VORONOI_CANDS)]
    stab_sz, raw_scuts = T23.compute_stabilizer_voronoi(G57, sgr, F_hi, max_sym=32)
    if vor_idx < 0 and stab_sz > 1:
        best_sp = 1e9
        for F_try in VORONOI_CANDS:
            _, sc_try = T23.compute_stabilizer_voronoi(G57, sgr, F_try, max_sym=32)
            sp_try, _, _ = R6E.widest_pair_in_box([c[1] for c in init_cuts] + [s[2] for s in sc_try])
            if sp_try < best_sp:
                best_sp = sp_try; F_hi = F_try; raw_scuts = sc_try

    ctx = R6E.SharedOrbitContext(G57, sgr, MC, used, loc_lines, init_cuts, raw_scuts, K)
    if bwis:
        ctx.add_hot_words(bwis[:90], max_seed_act=55)
    # Register verified I/3 witness if in W
    i3 = np.eye(3, dtype=complex) / 3.0
    if E.check_in_W(MC, i3, tol=1e-9)[0]:
        ctx.register_w_witness(i3)
    print(f"  [{label}] start: nw={MC.nw} comp={MC.is_complete} cuts={len(init_cuts)} "
          f"bwis={len(bwis)} w_act={len(ctx.w_act)} stab={stab_sz} nsym={len(raw_scuts)} "
          f"msp={max_span:.4f} (prep {time.time()-t0:.1f}s)", flush=True)

    deadline = t0 + t_bud
    stats = {"t0": t0, "leaves": 0, "empty_leaves": 0, "clique_leaves": 0, "tree_leaves": 0,
             "g_splits": 0, "max_g_depth": 0, "collapsed": 0, "dfs_nodes": 0}
    spec, tnode = solve_box_r7(
        ctx, (), extra_wis, 0, max_gd, max_gl, ncap, lsec, deadline, stats,
        seed=seed, ref_G_hint=i3, label=label,
        early_s=early_s, early_d=early_d, prefer_widest=prefer_widest,
    )
    sec = round(time.time() - t0, 3)
    if isinstance(spec, dict) and spec.get("type") == "empty_W":
        return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K, "arm": arm,
                 "tier": "empty_W", "n_cuts": len(spec["cuts"]), "sec": sec},
                {"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": spec})
    if isinstance(spec, tuple) and spec[0] == "ROOT_CLIQUE":
        cobj, nc, ns = R6E._compact_root_clique(ctx, spec[1], spec[2])
        if ns:
            cobj["voronoi_F"] = list(F_hi)
        return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K, "arm": arm,
                 "tier": "clique", "n_cuts": nc, "n_sym": ns, "stab": stab_sz, "sec": sec},
                {"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": cobj})
    if tnode is not None:
        cobj, n_nodes, n_G, nc, ns, npr = R6E._compact_tree_output(ctx, tnode)
        if ns:
            cobj["voronoi_F"] = list(F_hi)
        return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K, "arm": arm,
                 "tier": "tree", "nodes": n_nodes, "nG": n_G, "n_words": len(cobj["words"]),
                 "n_cuts": nc, "n_sym": ns, "n_prunes": npr, "leaves": stats["leaves"],
                 "emp_leaves": stats["empty_leaves"], "clq_leaves": stats["clique_leaves"],
                 "max_gd": stats["max_g_depth"], "collapsed": stats["collapsed"],
                 "stab": stab_sz, "nsolve": ctx.nsolve_total, "sec": sec},
                {"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": cobj})

    return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K, "arm": arm,
             "tier": "unresolved", "w_cuts": len(ctx.word_cuts), "w_act": len(ctx.w_act),
             "stab": stab_sz, "span": round(max_span, 4), "leaves_done": stats["leaves"],
             "emp_leaves": stats["empty_leaves"], "g_splits": stats["g_splits"],
             "max_gd": stats["max_g_depth"], "collapsed": stats["collapsed"],
             "dfs_nodes": stats["dfs_nodes"], "nsolve": ctx.nsolve_total, "sec": sec},
            None)


def load_r7_entries():
    out = {}
    for p in sorted(glob.glob(os.path.join(R7, "certs", "hybrid_e57_titov_r7_s*.json.gz"))):
        d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        for e in d["entries"]:
            out[(tuple(e["bases"]), tuple(e["titov"]))] = e
    return out


def save_r7_shards(entries_dict, max_shard_bytes=8_800_000, level=9):
    cert_dir = os.path.join(R7, "certs")
    ordered = sorted(entries_dict.values(), key=lambda e: (e["tag"], e["bases"], e["titov"]))
    if not ordered:
        return []
    raw_cap = int(max_shard_bytes * 3.4)
    shards = []; cur = []; csz = 0
    for e in ordered:
        es = len(json.dumps(e, separators=(",", ":")))
        if cur and csz + es > raw_cap:
            shards.append(cur); cur = [e]; csz = es
        else:
            cur.append(e); csz += es
    if cur:
        shards.append(cur)
    final = []
    def push_shard(sh):
        buf = gzip.compress(
            json.dumps({"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": sh},
                       separators=(",", ":")).encode("utf-8"),
            compresslevel=level,
        )
        if len(buf) <= max_shard_bytes or len(sh) == 1:
            final.append((sh, buf))
        else:
            mid = len(sh) // 2
            push_shard(sh[:mid]); push_shard(sh[mid:])
    for sh in shards:
        push_shard(sh)
    written = []
    for si, (sh, buf) in enumerate(final, 1):
        op = os.path.join(cert_dir, f"hybrid_e57_titov_r7_s{si:02d}.json.gz")
        tp = op + ".tmp"
        with open(tp, "wb") as f:
            f.write(buf)
        os.replace(tp, op)
        written.append((os.path.basename(op), len(sh), len(buf)))
    for old_p in sorted(glob.glob(os.path.join(cert_dir, "hybrid_e57_titov_r7_s*.json.gz"))):
        if os.path.basename(old_p) not in {w[0] for w in written}:
            os.remove(old_p)
    return written


def _entry_cost(ent):
    pr = ent["proof"]
    if pr["type"] != "tree":
        return (0, 0)
    stk = [pr["tree"]]; nd = 0
    while stk:
        x = stk.pop(); nd += 1
        if x[0] == "G": stk.append(x[2]); stk.append(x[3])
        elif x[0] == "F": stk.append(x[3])
        elif x[0] == "B": stk.extend(x[2])
    return (1, nd)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=4)
    ap.add_argument("--w-budget", type=float, default=14.0)
    ap.add_argument("--t-budget", type=float, default=360.0)
    ap.add_argument("--node-cap", type=int, default=3500)
    ap.add_argument("--local-sec", type=float, default=10.0)
    ap.add_argument("--max-gd", type=int, default=9)
    ap.add_argument("--max-gl", type=int, default=128)
    ap.add_argument("--early-s", type=int, default=10)
    ap.add_argument("--early-d", type=float, default=0.04)
    ap.add_argument("--vor-idx", type=int, default=-1)
    ap.add_argument("--seed-off", type=int, default=17)
    ap.add_argument("--portfolio", action="store_true")
    ap.add_argument("--pass-tag", type=str, default="p1")
    args = ap.parse_args()
    assert 1 <= args.procs <= 6, "Concurrency cap <= 6!"

    # Load R5 S_words hints
    r5_hints = {}
    for l in open(os.path.join(R5, "results", "hybrid_e57_titov.jsonl")):
        r = json.loads(l)
        r5_hints[(tuple(r["bases"]), tuple(r["titov"]))] = r.get("clique_words") or r.get("S_words") or ()

    entries = load_r7_entries()
    rem_targets = [t for t in TARGETS if (tuple(t[1]), tuple(t[2])) not in entries]
    tasks = []
    for tag, bt, tt, sz, m, K in rem_targets:
        k = (tuple(bt), tuple(tt))
        base_seed = sum(bt) * 19 + sum(tt) * 37 + args.seed_off
        if args.portfolio:
            # Arm A: deep DFS, minimal G-split (tries depth=0..3 directly)
            tasks.append((tag, bt, tt, sz, m, K, r5_hints.get(k, ()),
                          max(args.w_budget, 24.0), args.t_budget,
                          32000, 95.0, 3, 16, -1, base_seed + 101,
                          "deep", 18, 0.065, False))
            # Arm B: balanced multi-level G-split with alternating widest-diameter bisection
            tasks.append((tag, bt, tt, sz, m, K, r5_hints.get(k, ()),
                          max(args.w_budget, 24.0), args.t_budget,
                          18000, 38.0, 6, 48, 1, base_seed + 307,
                          "wide", 10, 0.038, True))
        else:
            tasks.append((tag, bt, tt, sz, m, K, r5_hints.get(k, ()),
                          args.w_budget, args.t_budget, args.node_cap, args.local_sec,
                          args.max_gd, args.max_gl, args.vor_idx, base_seed,
                          "std", args.early_s, args.early_d, False))

    print(f"=== Round 7 final-4 hybrid certifier [{args.pass_tag}]: {len(tasks)} tasks "
          f"for {len(rem_targets)} rem orbits (already={len(entries)}/4, portfolio={args.portfolio}, "
          f"procs={min(args.procs, max(1, len(tasks)))}, t={args.t_budget}s) ===", flush=True)
    if not tasks:
        return

    t0 = time.time()
    infos = []
    with Pool(min(args.procs, len(tasks))) as pool:
        for info, ent in pool.imap_unordered(_worker, tasks):
            infos.append(info)
            if ent is not None:
                ek = (tuple(ent["bases"]), tuple(ent["titov"]))
                kept = False
                if ek not in entries or _entry_cost(ent) < _entry_cost(entries[ek]):
                    entries[ek] = ent
                    kept = True
                    sh = save_r7_shards(entries, level=9)
                else:
                    sh = "kept_smaller"
                print(f"  *** SOLVED {info['tag']} tt={info['titov']} [{info['arm']}] kept={kept} -> {info['tier']} "
                      f"nodes={info.get('nodes',0)} nG={info.get('nG',0)} max_gd={info.get('max_gd',0)} "
                      f"leaves={info.get('leaves',1)} emp={info.get('emp_leaves',0)} "
                      f"cuts={info.get('n_cuts',0)} sym={info.get('n_sym',0)} sec={info['sec']}s | "
                      f"R7={len(entries)}/4 shards={sh}", flush=True)
            else:
                print(f"  --- UNRES  {info['tag']} tt={info['titov']} [{info['arm']}] leaves_done={info['leaves_done']} "
                      f"emp={info['emp_leaves']} g_splits={info['g_splits']} max_gd={info['max_gd']} "
                      f"dfs={info['dfs_nodes']} sec={info['sec']}s", flush=True)

    log_p = os.path.join(R7, "results", f"certify_4_r7_{args.pass_tag}.jsonl")
    with open(log_p, "w", encoding="utf-8") as f:
        for info in sorted(infos, key=lambda x: (x["tag"], x["titov"], x.get("arm", ""))):
            f.write(json.dumps(info) + "\n")
    sh = save_r7_shards(entries, level=9)
    print(f"DONE [{args.pass_tag}] in {time.time()-t0:.1f}s: R7={len(entries)}/4 "
          f"(CUM={275+len(entries)}/279), shards={sh}", flush=True)


if __name__ == "__main__":
    main()
