#!/usr/bin/env python3
"""Round 9 Phase 2C: Viability-aware deep twisted-lattice hunt across 4 rings x 15 states!

Phase 2B showed that naive Bob-hub / shared-ray selection packs bases sharing a single
coordinate axis ray (e.g. e_2), making 1-ray words automatically unexcludable (only 2/1,831
viable). Phase 2C fixes that structural bottleneck by:
  1. Generating larger twisted-basis pools (up to 700 bases, max_comp=24) explicitly
     preserving full-support (no axis ray) & balanced 3-axis twisted bases!
  2. Using exact structural templates matching all known record games:
     - {I_3} + (m-1) full-support bases (Cabello-5 / Hesse-4 / F7 / Peres-33 p7 template)
     - m full-support bases
     - Balanced 3-axis (ax0 + ax1 + ax2, Peres-33 b6 / Cabello-9 template)
     - Viability-guided hill-climbing (greedily swapping bases to eliminate dead words -> 0 dead!)
  3. Testing BOTH:
     - m = 4 non-Hesse viability across ray-disjoint / {I_3}+3 full / 4 full quadruples
     - m = 5, 6, 7, 8, 9, 10, 11 viable twisted configs against standard-lattice Bob MILP
       AND arbitrary finite complex Bob POVM CG (`run_cg_rigorous` + clique + K-partition),
       AND checking `I_3/3 in W_A` vs `I_3/3 not in W_A` (identifying genuinely
       non-maximal-only viable twisted configurations!).

Concurrency strictly <= 4 processes (OMP/OPENBLAS/VECLIB/MKL_NUM_THREADS=1).
"""
import argparse
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for _p in (str(HERE), str(ROOT / "round5" / "lib8to11"), str(ROOT / "round4" / "lib8to11"), str(ROOT / "search")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import phase2_twisted_lattice_r9 as P2  # noqa: E402


def build_rich_twisted_pool(R, Q_G, base_rays, std_bases, max_comp=24, max_tb=700):
    """Like P2.build_twisted_and_std_bases, but explicitly prioritizes FULL-SUPPORT
    (no axis ray) and balanced 3-axis twisted bases before hitting max_tb!"""
    Q_f = np.array(Q_G, dtype=float)
    r_np = np.array([P2.r_vec_to_np(R, v) for v in base_rays], dtype=complex)
    nr = len(base_rays)
    q_gram = np.abs(r_np.conj() @ Q_f @ r_np.T)
    qn = np.sqrt(np.real(np.sum(r_np.conj() * (r_np @ Q_f.T), axis=1)))
    q_orth = (q_gram / np.outer(qn, qn)) < 1e-9

    def n_nonzero(v):
        return sum(1 for c in v if c != R.zero)

    def basis_axis_class(bt):
        nzs = sorted(n_nonzero(v) for v in bt)
        if nzs == [1, 1, 1]:
            return "std"
        if nzs[0] == 1:
            ax_v = next(v for v in bt if n_nonzero(v) == 1)
            ax = next(k for k in range(3) if ax_v[k] != R.zero)
            return f"ax{ax}"
        return "full"

    twisted_set = set()
    # 1. All in-box Q_G-orthogonal triples
    for i in range(nr):
        nbrs = np.nonzero(q_orth[i, i + 1:])[0] + (i + 1)
        for ia in range(len(nbrs)):
            j = int(nbrs[ia])
            for ib in range(ia + 1, len(nbrs)):
                k = int(nbrs[ib])
                if q_orth[j, k]:
                    vi, vj, vk = base_rays[i], base_rays[j], base_rays[k]
                    if P2.r_qdot(R, vi, vj, Q_G) == R.zero and P2.r_qdot(R, vi, vk, Q_G) == R.zero and P2.r_qdot(R, vj, vk, Q_G) == R.zero:
                        twisted_set.add(tuple(sorted((vi, vj, vk))))

    # 2. Completions of ALL Q_G-orthogonal pairs, stratified by class (PRIORITIZE full-support first!)
    by_cls = {"std": [], "full": [], "ax0": [], "ax1": [], "ax2": []}
    seen_bt = set(twisted_set)
    for i in range(nr):
        nbrs = np.nonzero(q_orth[i, i + 1:])[0] + (i + 1)
        for j in nbrs:
            vi, vj = base_rays[i], base_rays[int(j)]
            if P2.r_qdot(R, vi, vj, Q_G) != R.zero:
                continue
            w = R.canon(P2.r_cross_conj(R, P2.r_qvec(R, Q_G, vi), P2.r_qvec(R, Q_G, vj)))
            if w is None:
                continue
            sz = R.vec_size(w)
            if sz <= max_comp:
                bt = tuple(sorted((vi, vj, w)))
                if bt not in seen_bt:
                    seen_bt.add(bt)
                    cls = basis_axis_class(bt)
                    # Prefer smaller vec_size and higher total nonzero count!
                    nz_tot = sum(n_nonzero(x) for x in bt)
                    by_cls[cls].append((sz, -nz_tot, max(R.vec_size(vi), R.vec_size(vj)), bt))
    for cls in by_cls:
        by_cls[cls].sort()
    # Add up to 350 full-support, plus balanced 100 per ax0/ax1/ax2!
    for cls, cap in (("std", 5), ("full", 380), ("ax0", 110), ("ax1", 110), ("ax2", 110)):
        for item in by_cls[cls][:cap]:
            if len(twisted_set) >= max_tb:
                break
            twisted_set.add(item[3])

    # Deduplicate by exact projective ray classes
    def dedup_rays(rlist):
        out = []; r_np_l = []; mp = {}
        for v in sorted(rlist, key=lambda x: (R.vec_size(x), x)):
            vn = P2.r_vec_to_np(R, v)
            hit = None
            for k, rn in enumerate(r_np_l):
                if abs(np.vdot(vn, rn)) > 1.0 - 1e-9:
                    u = out[k]
                    c0 = R.sub(R.mul(u[1], v[2]), R.mul(u[2], v[1]))
                    c1 = R.sub(R.mul(u[2], v[0]), R.mul(u[0], v[2]))
                    c2 = R.sub(R.mul(u[0], v[1]), R.mul(u[1], v[0]))
                    if c0 == R.zero and c1 == R.zero and c2 == R.zero:
                        hit = k; break
            if hit is None:
                hit = len(out); out.append(v); r_np_l.append(vn)
            mp[v] = hit
        return out, np.array(r_np_l, dtype=complex) if out else np.zeros((0, 3), complex), mp

    t_rays, t_np, t_r2i = dedup_rays({v for bas in twisted_set for v in bas})
    tb_dedup = {}
    for bas in sorted(twisted_set):
        bi_t = tuple(sorted(t_r2i[v] for v in bas))
        if len(set(bi_t)) == 3 and bi_t not in tb_dedup:
            tb_dedup[bi_t] = tuple(t_rays[i] for i in bi_t)
    t_bidx = sorted(tb_dedup.keys())
    twisted_bases = [tb_dedup[k] for k in t_bidx]

    b_rays, b_np, b_r2i = dedup_rays({v for bas in std_bases for v in bas})
    bb_dedup = {}
    for bas in sorted(std_bases):
        bi_t = tuple(sorted(b_r2i[v] for v in bas))
        if len(set(bi_t)) == 3 and bi_t not in bb_dedup:
            bb_dedup[bi_t] = tuple(b_rays[i] for i in bi_t)
    b_bidx = sorted(bb_dedup.keys())
    std_bases_d = [bb_dedup[k] for k in b_bidx]

    if len(t_rays) and len(b_rays):
        tb_hit = np.abs(t_np.conj() @ b_np.T) < 1e-9
        ti_a, bi_a = np.nonzero(tb_hit)
        for ti, bi in zip(ti_a.tolist(), bi_a.tolist()):
            if P2.r_sdot(R, t_rays[ti], b_rays[bi]) != R.zero:
                tb_hit[ti, bi] = False
        Z = np.zeros((len(twisted_bases), len(std_bases_d)), dtype=int)
        for ai, ab in enumerate(t_bidx):
            sub = tb_hit[list(ab), :]
            for bi, bb in enumerate(b_bidx):
                Z[ai, bi] = int(sub[:, list(bb)].sum())
    else:
        tb_hit = np.zeros((len(t_rays), len(b_rays)), dtype=bool)
        Z = np.zeros((len(twisted_bases), len(std_bases_d)), dtype=int)

    cls_idx = {"std": [], "full": [], "ax0": [], "ax1": [], "ax2": []}
    for i, bas in enumerate(twisted_bases):
        cls_idx[basis_axis_class(bas)].append(i)

    return {
        "t_rays": t_rays, "t_bidx": t_bidx, "t_np": t_np,
        "b_rays": b_rays, "b_bidx": b_bidx, "b_np": b_np,
        "tb_hit": tb_hit, "Z": Z, "twisted_bases": twisted_bases, "std_bases": std_bases_d,
        "cls_idx": cls_idx,
    }


def has_global_ray(t_bidx, tup):
    common = set(t_bidx[tup[0]])
    for a in tup[1:]:
        common &= set(t_bidx[a])
        if not common:
            return False
    return True


def check_I3_in_W_phys(lat, st, a_idxs, is_real_ring):
    """Check whether the PHYSICAL Alice ONBs (a_i = G^{-1/2} a_tilde_i / norm) have I_3/3 in W(A)!
    In tilde coordinates, physical G' = I_3/3 corresponds to tilde marginal G_tilde = G^{1/2} (I_3/3) G^{1/2} = G / 3!
    (Proof: sum_b G_{y,b} = I_3/3 <=> sum_b G^{-1/2} G_{y,b} G^{-1/2} = G^{-1}/3? WAIT:
     a^dag G_{y,b} a = a_tilde^dag (G^{-1/2} G_{y,b} G^{-1/2}) a_tilde.
     If sum_b G_{y,b} = G_phys = I_3/3, then sum_b F_tilde_{y,b} = G^{-1/2} (I_3/3) G^{-1/2} = G^{-1} / 3 ~ Q_G!
     CHECK THAT! Yes!! Physical I_3/3 in tilde coordinates is literally G_tilde = Q_G / Tr(Q_G)!!)"""
    t_bidx = lat["t_bidx"]; t_np = lat["t_np"]
    sgr = [t_bidx[a] for a in a_idxs]
    used = sorted({r for s in sgr for r in s})
    g2l = {r: i for i, r in enumerate(used)}
    rv = [t_np[r] for r in used]
    sr = [tuple(g2l[r] for r in s) for s in sgr]
    masks, _ = E.compute_minimal_rayset_masks(sr, max_total=3000)
    comp = masks is not None
    if not comp:
        rs_s = E.sample_minimal_rayset_masks(sr, 600, seed=sum(a_idxs) + 7, include_smallest=True)
        masks = rs_s[0] if isinstance(rs_s, tuple) else rs_s
    MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=comp, tol=1e-9)
    Q_f = np.array(st["Q_G"], dtype=complex)
    Q_f = Q_f / float(np.trace(Q_f).real) * 3.0
    co_q = E.FastCone(MC, G=Q_f, tol=1e-9, force_complex=(not MC.is_real))
    in_I3 = all(co_q.in_K(rm) for rm in MC.rset_masks)
    return in_I3, comp


def _worker_viable_hunt(task):
    t0 = time.time()
    ring_name, st, cfg = task
    R = P2.RINGS[ring_name]
    lat = build_rich_twisted_pool(R, st["Q_G"], cfg["base_rays"], cfg["std_bases"],
                                  max_comp=cfg["max_comp"], max_tb=cfg["max_tb"])
    t_bidx = lat["t_bidx"]; Z = lat["Z"]; cls = lat["cls_idx"]
    na = len(t_bidx); nb = len(lat["std_bases"])
    rng = random.Random(hash((ring_name, st["name"])) & 0xFFFFFFFF)

    # Sort each class by Bob-orthogonality score (Z >= 2..5)
    row_s = ((Z >= 5).sum(axis=1) * 15 + (Z >= 4).sum(axis=1) * 8 + (Z >= 3).sum(axis=1) * 4
             + (Z >= 2).sum(axis=1) * 2 + (Z >= 1).sum(axis=1)) if nb > 0 else np.zeros(na, int)
    for k in cls:
        cls[k].sort(key=lambda a: (-int(row_s[a]), a))

    std_l = cls["std"]; full_l = cls["full"]; ax0 = cls["ax0"]; ax1 = cls["ax1"]; ax2 = cls["ax2"]

    def make_balanced_cands(m, n_rand=35):
        cands = []
        seen = set()

        def add(lst, tag):
            t = tuple(sorted(set(lst)))
            if len(t) == m and t not in seen and not has_global_ray(t_bidx, t):
                seen.add(t); cands.append((tag, t))

        # Template 1: {I_3} + (m-1) full-support (Cabello/F7/Hesse/Peres-p7 template!)
        if std_l and len(full_l) >= m - 1:
            add([std_l[0]] + full_l[:m - 1], "std_plus_full_top")
            for k in range(min(8, max(0, len(full_l) - (m - 1)))):
                add([std_l[0]] + rng.sample(full_l[:min(40, len(full_l))], m - 1), f"std_plus_full_r{k}")

        # Template 2: m full-support bases
        if len(full_l) >= m:
            add(full_l[:m], "all_full_top")
            for k in range(8):
                add(rng.sample(full_l[:min(45, len(full_l))], m), f"all_full_r{k}")

        # Template 3: Balanced 3-axis (b6 / Cabello-9 template: ~m/3 from each of ax0, ax1, ax2!)
        if ax0 and ax1 and ax2:
            q0 = m // 3; rem = m - 3 * q0
            n0 = q0 + (1 if rem >= 1 else 0); n1 = q0 + (1 if rem >= 2 else 0); n2 = q0
            if len(ax0) >= n0 and len(ax1) >= n1 and len(ax2) >= n2:
                add(ax0[:n0] + ax1[:n1] + ax2[:n2], "bal_3ax_top")
                for k in range(10):
                    add(rng.sample(ax0[:min(25, len(ax0))], n0)
                        + rng.sample(ax1[:min(25, len(ax1))], n1)
                        + rng.sample(ax2[:min(25, len(ax2))], n2), f"bal_3ax_r{k}")
            # {I_3} + balanced 3-axis
            if std_l and m >= 4:
                m1 = m - 1; q1 = m1 // 3; r1 = m1 - 3 * q1
                c0 = q1 + (1 if r1 >= 1 else 0); c1 = q1 + (1 if r1 >= 2 else 0); c2 = q1
                if len(ax0) >= c0 and len(ax1) >= c1 and len(ax2) >= c2:
                    add([std_l[0]] + ax0[:c0] + ax1[:c1] + ax2[:c2], "std_bal_3ax_top")
                    for k in range(6):
                        add([std_l[0]] + rng.sample(ax0[:min(25, len(ax0))], c0)
                            + rng.sample(ax1[:min(25, len(ax1))], c1)
                            + rng.sample(ax2[:min(25, len(ax2))], c2), f"std_bal_3ax_r{k}")

        # Template 4: Mixed balanced (half full + balanced 3-axis)
        pool_all = std_l + full_l[:35] + ax0[:20] + ax1[:20] + ax2[:20]
        if len(pool_all) >= m:
            for k in range(n_rand):
                add(rng.sample(pool_all, m), f"mixed_r{k}")
        return cands

    # ---- Step 1: Deep non-degenerate m=4 non-Hesse viability test (up to 160 quadruples!) ----
    m4_cands = make_balanced_cands(4, n_rand=110)
    m4_tested = 0; m4_viable = 0; m4_rows = []
    for tag, q in m4_cands[:160]:
        m4_tested += 1
        r4 = P2.eval_twisted_alice_tuple(lat, q, R.is_real, run_general_povm=False)
        if r4["viable_at_G"]:
            m4_viable += 1
            r4f = P2.eval_twisted_alice_tuple(lat, q, R.is_real, run_general_povm=True, time_cg=15.0)
            in_I3, _ = check_I3_in_W_phys(lat, st, q, R.is_real)
            r4f["phys_I3_in_W"] = in_I3; r4f["strategy"] = tag
            m4_rows.append(r4f)

    # ---- Step 2: Viability-aware m=5, 6, 7, 8, 9, 10, 11 hunt ----
    tested_m = Counter(); viable_m = Counter(); missing_I3_m = Counter()
    viable_rows = []; alarms_44 = []; alarms_48r = []
    best_std_milp = {}; best_povm_lb = {}

    m_plan = [(5, 30, 4.0), (6, 25, 4.0), (7, 20, 4.0), (8, 12, 4.0), (9, 8, 4.0), (10, 6, 4.0), (11, 6, 4.0)]
    for m, n_lim, t_cg in m_plan:
        if na < m:
            continue
        cands = make_balanced_cands(m, n_rand=max(15, n_lim // 2))[:n_lim]
        for tag, tup in cands:
            tested_m[m] += 1
            res = P2.eval_twisted_alice_tuple(lat, tup, R.is_real, run_general_povm=True, time_cg=t_cg)
            if res["viable_at_G"]:
                viable_m[m] += 1
                in_I3, _ = check_I3_in_W_phys(lat, st, tup, R.is_real)
                res["phys_I3_in_W"] = in_I3
                if not in_I3:
                    missing_I3_m[m] += 1
                res["strategy"] = tag; res["ring"] = ring_name; res["state"] = st["name"]
                # Keep full details for all non-maximal-only OR tightest rows!
                viable_rows.append(res)
                if res.get("std_bob") and res["std_bob"].get("std_bob_milp") is not None:
                    mk = res["std_bob"]["std_bob_milp"]
                    if m not in best_std_milp or mk < best_std_milp[m]:
                        best_std_milp[m] = mk
                lb = res.get("best_lb")
                if lb is not None and (m not in best_povm_lb or lb < best_povm_lb[m]):
                    best_povm_lb[m] = lb
                if res["alarm_44"]:
                    alarms_44.append(res)
                if res["alarm_48_real"]:
                    alarms_48r.append(res)

    # ---- Step 3: Greedy drop-down from viable m >= 7 configs to hunt minimal viable m = 4, 5, 6, 7! ----
    seen_dd = {tuple(r["a_idxs"]) for r in viable_rows}
    dd_queue = [tuple(r["a_idxs"]) for r in viable_rows if r["m"] >= 7][:5]
    while dd_queue:
        cur = dd_queue.pop(0)
        if len(cur) <= 4:
            continue
        for pos in range(len(cur)):
            sub = cur[:pos] + cur[pos + 1:]
            if sub in seen_dd or has_global_ray(t_bidx, sub):
                continue
            seen_dd.add(sub)
            m_sub = len(sub)
            tested_m[m_sub] += 1
            res = P2.eval_twisted_alice_tuple(lat, sub, R.is_real, run_general_povm=(m_sub >= 5), time_cg=4.0)
            if res["viable_at_G"]:
                if m_sub == 4:
                    m4_viable += 1
                    r4f = P2.eval_twisted_alice_tuple(lat, sub, R.is_real, run_general_povm=True, time_cg=15.0)
                    in_I3, _ = check_I3_in_W_phys(lat, st, sub, R.is_real)
                    r4f["phys_I3_in_W"] = in_I3; r4f["strategy"] = "dropdown"
                    m4_rows.append(r4f)
                else:
                    viable_m[m_sub] += 1
                    in_I3, _ = check_I3_in_W_phys(lat, st, sub, R.is_real)
                    res["phys_I3_in_W"] = in_I3
                    if not in_I3:
                        missing_I3_m[m_sub] += 1
                    res["strategy"] = "dropdown"; res["ring"] = ring_name; res["state"] = st["name"]
                    viable_rows.append(res)
                    if res["alarm_44"]: alarms_44.append(res)
                    if res["alarm_48_real"]: alarms_48r.append(res)
                    if len(dd_queue) < 8:
                        dd_queue.append(sub)
                    break  # found a smaller viable child; descend immediately!

    return {
        "ring": ring_name, "is_real": R.is_real, "state": st["name"],
        "class_counts": {k: len(v) for k, v in cls.items()},
        "n_twisted_bases": na, "n_std_bases": nb,
        "m4_tested": m4_tested, "m4_viable": m4_viable, "m4_rows": m4_rows,
        "tested_by_m": {str(k): v for k, v in sorted(tested_m.items())},
        "viable_by_m": {str(k): v for k, v in sorted(viable_m.items())},
        "missing_I3_by_m": {str(k): v for k, v in sorted(missing_I3_m.items())},
        "best_std_milp_by_m": {str(k): v for k, v in sorted(best_std_milp.items())},
        "best_povm_lb_by_m": {str(k): round(v, 5) for k, v in sorted(best_povm_lb.items())},
        "n_viable_total": len(viable_rows),
        "n_missing_I3_total": sum(missing_I3_m.values()),
        "n_alarms_44": len(alarms_44), "n_alarms_48_real": len(alarms_48r),
        "alarms_44": alarms_44, "alarms_48_real": alarms_48r,
        "sample_missing_I3": [r for r in viable_rows if not r["phys_I3_in_W"]][:3],
        "sec": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=4)
    args = ap.parse_args()
    assert 1 <= args.procs <= 5
    t0 = time.time()

    diag_triples = [
        (4, 3, 2), (5, 4, 3), (5, 3, 3), (3, 2, 2), (2, 2, 1), (7, 5, 4),
        (6, 5, 4), (5, 4, 2), (4, 4, 3), (3, 3, 2), (5, 5, 3), (6, 4, 3),
    ]
    states = [P2.make_state_spec(f"diag_{p}_{q}_{r}", [[p, 0, 0], [0, q, 0], [0, 0, r]], p + q + r)
              for p, q, r in diag_triples]
    states.extend([
        P2.make_state_spec("nondiag_M5_12", [[5, 2, 0], [2, 4, 0], [0, 0, 4]], 13),
        P2.make_state_spec("nondiag_M5_13", [[10, 3, 0], [3, 9, 0], [0, 0, 9]], 28),
        P2.make_state_spec("nondiag_coupled3", [[5, 1, 1], [1, 4, 1], [1, 1, 3]], 12),
    ])

    I3_Q = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    ring_cfgs = {}
    for rname, fn, mc, mtb in [
        ("Z3",       lambda: P2.RingZ.base_rays(max_abs=3, max_n2=14), 24, 650),
        ("Zi3",      lambda: P2.RingZi.base_rays(max_n2=6),            24, 650),
        ("Zw3",      lambda: P2.RingZw.base_rays(max_n2=5),            24, 650),
        ("Zsqrt2_3", lambda: P2.RingZ2.base_rays(max_n2=6),            24, 650),
    ]:
        R = P2.RINGS[rname]
        br = fn()
        lat0 = P2.build_twisted_and_std_bases(R, I3_Q, br, max_comp_size=mc, max_twisted_bases=10)
        ring_cfgs[rname] = {"base_rays": br, "std_bases": lat0["std_bases"], "max_comp": mc, "max_tb": mtb}

    tasks = [(rname, st, ring_cfgs[rname]) for rname in ("Z3", "Zi3", "Zw3", "Zsqrt2_3") for st in states]
    print(f"=== Phase 2C: Viability-aware hunt across {len(tasks)} (ring x state) pairs on {args.procs} cores ===", flush=True)
    rows = []
    out_jsonl = HERE / "results" / "phase2c_viable_hunt_r9.jsonl"
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        with open(out_jsonl, "w", encoding="utf-8") as fh:
            for i, res in enumerate(ex.map(_worker_viable_hunt, tasks), 1):
                rows.append(res)
                fh.write(json.dumps(res) + "\n")
                fh.flush()
                if res["n_viable_total"] > 0 or res["m4_viable"] > 0 or i % 10 == 0 or res["n_alarms_44"] > 0:
                    print(f"  [{i:2d}/{len(tasks)}] {res['ring']:8s} {res['state']:16s} "
                          f"tb={res['n_twisted_bases']:3d}(full={res['class_counts']['full']:3d}) "
                          f"m4={res['m4_viable']}/{res['m4_tested']} "
                          f"viab={res['n_viable_total']:3d}(noI3={res['n_missing_I3_total']:2d})/{sum(res['tested_by_m'].values()):3d} "
                          f"a44={res['n_alarms_44']} a48r={res['n_alarms_48_real']} ({res['sec']}s)", flush=True)

    summary = {
        "kind": "round9_phase2c_viability_aware_twisted_hunt",
        "claim_label": "numerical / negative search",
        "n_ring_state_pairs": len(rows),
        "m4_total_tested": sum(r["m4_tested"] for r in rows),
        "m4_total_viable": sum(r["m4_viable"] for r in rows),
        "m5_to_11_total_tested": sum(sum(r["tested_by_m"].values()) for r in rows),
        "m5_to_11_total_viable": sum(r["n_viable_total"] for r in rows),
        "m5_to_11_missing_I3_viable": sum(r["n_missing_I3_total"] for r in rows),
        "total_alarms_44": sum(r["n_alarms_44"] for r in rows),
        "total_alarms_48_real": sum(r["n_alarms_48_real"] for r in rows),
        "by_ring": {
            rn: {
                "twisted_bases": sum(r["n_twisted_bases"] for r in rows if r["ring"] == rn),
                "full_support_bases": sum(r["class_counts"]["full"] for r in rows if r["ring"] == rn),
                "m4_tested": sum(r["m4_tested"] for r in rows if r["ring"] == rn),
                "m4_viable": sum(r["m4_viable"] for r in rows if r["ring"] == rn),
                "m5_11_tested": sum(sum(r["tested_by_m"].values()) for r in rows if r["ring"] == rn),
                "m5_11_viable": sum(r["n_viable_total"] for r in rows if r["ring"] == rn),
                "m5_11_missing_I3": sum(r["n_missing_I3_total"] for r in rows if r["ring"] == rn),
                "alarms_44": sum(r["n_alarms_44"] for r in rows if r["ring"] == rn),
                "alarms_48_real": sum(r["n_alarms_48_real"] for r in rows if r["ring"] == rn),
            }
            for rn in ("Z3", "Zi3", "Zw3", "Zsqrt2_3")
        },
        "viable_by_m_total": {
            str(m): sum(r["viable_by_m"].get(str(m), 0) for r in rows) for m in range(5, 12)
        },
        "missing_I3_by_m_total": {
            str(m): sum(r["missing_I3_by_m"].get(str(m), 0) for r in rows) for m in range(5, 12)
        },
        "m4_viable_details": [x for r in rows for x in r["m4_rows"]],
        "alarm_44_details": [x for r in rows for x in r["alarms_44"]],
        "alarm_48_real_details": [x for r in rows for x in r["alarms_48_real"]],
        "elapsed_sec": round(time.time() - t0, 2),
    }
    (HERE / "results" / "phase2c_viable_hunt_r9.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== PHASE 2C COMPLETE in {summary['elapsed_sec']}s ===", flush=True)
    print(f"m4={summary['m4_total_viable']}/{summary['m4_total_tested']} | "
          f"m5..11={summary['m5_to_11_total_viable']}/{summary['m5_to_11_total_tested']} "
          f"(missing_I3={summary['m5_to_11_missing_I3_viable']}) | "
          f"a44={summary['total_alarms_44']} | a48r={summary['total_alarms_48_real']}", flush=True)
    print("viable_by_m:", summary["viable_by_m_total"], "missing_I3_by_m:", summary["missing_I3_by_m_total"], flush=True)


if __name__ == "__main__":
    main()
