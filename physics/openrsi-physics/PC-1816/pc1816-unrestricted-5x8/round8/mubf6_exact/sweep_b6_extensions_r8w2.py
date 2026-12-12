#!/usr/bin/env python3
"""Bonus real-POVM extension sweep on `b6 = Peres-33 [2,3,5,6,8,9]` for m = 7..11:
Tests replacing 45-degree bisector ONBs with 4-outcome regular tetrahedron POVMs,
rotated tetrahedra, 6-outcome cuboctahedron POVM, and all 36 exact in-library
rank-1 4-outcome real Peres-33 POVMs (plus Peres-33 ONBs), targeting:
  - ANY < 45 game (K <= floor(44/m): T(7)=6, T(8)=5, T(9)=T(10)=T(11)=4)
  - ANY < 49 all-real game (e.g. 8x6=48, 9x5=45, 7x6=42, 10x4=40, 11x4=44)!

Concurrency: 1 process (fast, < 60s).
"""
import itertools
import json
import math
import os
import sys
import time
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

M6 = Path(__file__).resolve().parent
ROOT = M6.parents[1]
for _p in (
    str(ROOT / "round8" / "hunt_alg_povm"),
    str(ROOT / "round5" / "proj13"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
    str(ROOT / "search"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402
import povm_core_r8 as PC  # noqa: E402
import cover as COV  # noqa: E402

S2 = math.sqrt(2.0)


def nrm(v):
    a = np.asarray(v, dtype=float)
    return a / np.linalg.norm(a)


def check_tight_frame(vecs):
    """Verify uniform weights (3/k) sum to I_3 or solve positive weights summing to I_3."""
    k = len(vecs)
    us = [nrm(v) for v in vecs]
    M = np.column_stack([E.rvec6(np.outer(u, u)) for u in us])
    rhs = np.array([1.0, 1.0, 1.0, 0.0, 0.0, 0.0])
    # Try scipy linprog / nnls
    from scipy.optimize import nnls
    w, res = nnls(M, rhs)
    if res < 1e-10 and np.all(w > 1e-6):
        return True, w
    return False, None


def build_peres33():
    raw = []
    for p in set(itertools.permutations([1, 0, 0])): raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])): raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * S2])): raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * S2])): raw.append(p)
    V = HAG.dedup_rays(raw)
    bs, _, _, _ = HAG.bases_from_rays(V)
    return V, bs


def rot_axis(axis, theta):
    c, s = math.cos(theta), math.sin(theta)
    if axis == 0: return np.array([[1, 0, 0], [0, c, -s], [0, s, c]])
    if axis == 1: return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])
    return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])


def find_peres33_4o_povms(V):
    """Exact rank-1 4-outcome real POVMs formed inside Peres-33: axis + 3 planar rays."""
    found = []
    seen = set()
    G = np.abs(V @ V.T)
    for a in range(len(V)):
        orth = [j for j in range(len(V)) if G[a, j] < 1e-9]
        if len(orth) < 3:
            continue
        for tri in itertools.combinations(orth, 3):
            # Exclude if two are orthogonal (degenerate ONB + split)
            if any(G[tri[i], tri[j]] < 1e-9 for i in range(3) for j in range(i + 1, 3)):
                continue
            ok, w = check_tight_frame([V[a], V[tri[0]], V[tri[1]], V[tri[2]]])
            if ok:
                key = tuple(sorted((a,) + tri))
                if key not in seen:
                    seen.add(key)
                    found.append((key, [V[i] for i in key]))
    return found


def eval_cfg(label, s_vecs, m, probe_nm=4, seed=1):
    t0 = time.time()
    tgt_44 = 44 // m
    tgt_48 = 48 // m
    dv, sr = PC.dedup_setting_rays(s_vecs, tol=1e-8)
    MC = PC.build_mc_r8(dv, sr, max_exact=8000, seed=seed)
    i3 = np.eye(3, dtype=complex) / 3.0
    in_w, _ = E.check_in_W(MC, i3, tol=1e-9)
    if not in_w:
        wst, gs = PC.sample_extreme_W(MC, n_dirs=8, seed=seed)
        if wst == "W_empty":
            return {"label": label, "m": m, "target_44": tgt_44, "nr": MC.nr, "nl": MC.nl,
                    "nw": MC.nw, "comp": MC.is_complete, "w_status": "W_empty",
                    "excluded_44": True, "alarm_44": False, "alarm_48_real": False,
                    "sec": round(time.time() - t0, 3)}
        # dead at I, live W
        ex_all = True
        for gi, Gv in enumerate(gs[:probe_nm]):
            sr_g = PC.screen_state_povm(MC, tgt_44, G=Gv, cg_sec=3.0, escalate_sec=8.0, seed=seed + gi)
            if not sr_g["excluded"]:
                ex_all = False
        return {"label": label, "m": m, "target_44": tgt_44, "nr": MC.nr, "nl": MC.nl,
                "nw": MC.nw, "comp": MC.is_complete, "w_status": "dead_at_I_live_W",
                "nm_probed": min(len(gs), probe_nm), "excluded_44": ex_all,
                "alarm_44": not ex_all, "alarm_48_real": False, "sec": round(time.time() - t0, 3)}

    cone = PC.make_cone_safe(MC, G=i3)
    cg = PC.run_cg_rigorous(
        MC, cone, seed_proj=True, filter_seeds=False, seed_greedy=20,
        stop_lb=max(tgt_48 + 0.05, tgt_44 + 0.5), seconds=6.0, max_iter=45,
        node_budget=10000, multi_col=5, return_cols=True,
    )
    lb = float(cg["best_lb"]); lp = cg["lp_restricted"]
    milp_ub = None
    cols = cg.get("cols", [])
    if cols and MC.is_complete and MC.nw <= 6000 and (lp is None or lp <= tgt_48 + 1.5):
        kv, ch = COV.milp_min_cover(cols, MC.nw, time_limit=6.0)
        if kv is not None:
            um = 0
            for cm in ch: um |= cm
            if (um & MC.ALL).bit_count() == MC.nw:
                milp_ub = int(kv)
    excl_44 = lb > tgt_44 + 1e-6
    kpart_ok = False
    if not excl_44:
        eligs = [MC.elig_word(w) for w in range(MC.nw)]
        hard = sorted(range(MC.nw), key=lambda w: (eligs[w].bit_count(), w))
        ok_k, _, _ = RK.refute_kpart(MC, cone, K=tgt_44, seed_wis=hard[:tgt_44 + 5], max_steps=45, node_cap=25000, time_cap=4.0)
        if ok_k:
            excl_44 = True; kpart_ok = True
        elif cg.get("best_mu_vec") is not None:
            # Dual-support subset CG!
            mu = np.asarray(cg["best_mu_vec"])
            pos = np.where(mu > 1e-8)[0].tolist()
            if 5 <= len(pos) <= 120:
                MCs = E.MinConfig(dv, sr, rset_masks=[MC.rset_masks[w] for w in pos], is_complete=False, tol=1e-9)
                cs = PC.make_cone_safe(MCs, G=i3)
                cgs = PC.run_cg_rigorous(MCs, cs, seed_proj=True, seed_greedy=15, stop_lb=tgt_44 + 0.05, seconds=6.0, max_iter=50, node_budget=15000)
                if float(cgs["best_lb"]) > tgt_44 + 1e-6:
                    lb = max(lb, float(cgs["best_lb"]))
                    excl_44 = True

    # Probe extreme non-maximal vertices
    wst, gs = PC.sample_extreme_W(MC, n_dirs=probe_nm, seed=seed + 500)
    nm_ok = True; max_dI = 0.0
    for gi, Gv in enumerate(gs):
        max_dI = max(max_dI, float(np.linalg.norm(Gv - i3, "fro")))
        sr_g = PC.screen_state_povm(MC, tgt_44, G=Gv, cg_sec=3.0, escalate_sec=8.0, seed=seed + 600 + gi)
        if not sr_g["excluded"]:
            nm_ok = False

    alarm_44 = (not excl_44) or (not nm_ok) or (milp_ub is not None and m * milp_ub <= 44)
    alarm_48 = (milp_ub is not None and m * milp_ub <= 48)
    return {
        "label": label, "m": m, "target_44": tgt_44, "target_48_real": tgt_48,
        "outcomes": [len(s) for s in s_vecs],
        "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "total_min_raysets": MC.total_min_raysets,
        "comp": MC.is_complete, "w_status": "live_at_I",
        "best_lb": round(lb, 6), "lp_restricted": (None if lp is None else round(float(lp), 6)),
        "cg_complete": bool(cg["complete"]), "kpart_ref": kpart_ok,
        "milp_ub": milp_ub, "best_prod_ub": (m * milp_ub if milp_ub is not None else None),
        "nm_probed": len(gs), "nm_all_excl": nm_ok, "nm_max_dI": round(max_dI, 6),
        "excluded_44": excl_44 and nm_ok,
        "alarm_44": alarm_44, "alarm_48_real": alarm_48,
        "sec": round(time.time() - t0, 3),
    }


def main():
    t0 = time.time()
    V, bs = build_peres33()
    wcert = json.loads((ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json").read_text())
    def z2f(v): return nrm([c[0] + c[1] * S2 for c in v])
    b6 = [[z2f(v) for v in s] for s in wcert["bob_z2"][:6]]
    tet0 = [z2f(v) for v in wcert["bob_z2"][6]]  # {(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)}
    # Verify exact polyhedral POVMs:
    # Rotated tetrahedra (45 deg around z, x, y — aligns edges with coordinate axes & sqrt(2)!)
    tet_z45 = [rot_axis(2, math.pi / 4) @ v for v in tet0]  # {(sqrt(2),0,+-1), (0,sqrt(2),+-1)} -> IN PERES-33!!
    tet_x45 = [rot_axis(0, math.pi / 4) @ v for v in tet0]  # {(+-1,sqrt(2),0), (+-1,0,sqrt(2))} -> IN PERES-33!!
    tet_y45 = [rot_axis(1, math.pi / 4) @ v for v in tet0]  # {(sqrt(2),+-1,0), (0,+-1,sqrt(2))} -> IN PERES-33!!
    # Wait: {(sqrt(2),0,+-1), (0,sqrt(2),+-1)} ARE ALREADY IN PERES-33! Check completeness!
    for nm_t, tv in [("tet0", tet0), ("tet_z45", tet_z45), ("tet_x45", tet_x45), ("tet_y45", tet_y45)]:
        ok, w = check_tight_frame(tv)
        assert ok, f"{nm_t} not tight frame!"
    # 6-outcome cuboctahedron {(1,+-1,0), (1,0,+-1), (0,1,+-1)} (all 6 rays are Peres-33 45-deg bisectors!)
    cuboct = [nrm(v) for v in [(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]]
    assert check_tight_frame(cuboct)[0]
    # 6-outcome icosahedron {(0,1,+-phi), (1,+-phi,0), (+-phi,0,1)}
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    icosa = [nrm(v) for v in [(0,1,phi),(0,1,-phi),(1,phi,0),(1,-phi,0),(phi,0,1),(-phi,0,1)]]
    assert check_tight_frame(icosa)[0]
    # 6-outcome Peres-33 sqrt(2) rays (wait: those are inside b6 already!)
    # 36 in-library Peres-33 4-outcome POVMs
    p4_list = find_peres33_4o_povms(V)
    print(f"Found {len(p4_list)} exact in-library Peres-33 4-outcome POVMs (plus tet0, tet_xyz45, cuboct, icosa)", flush=True)

    bis_idx = [1, 4, 7]
    p7_idx = [0, 10, 11, 12, 13, 14, 15]
    def onb(bi): return [V[r] for r in bs[bi]]

    configs = []
    # m = 7 variants of b6 + 1 polyhedral POVM
    configs.append(("b6+tet0", b6 + [tet0]))
    configs.append(("b6+tet_z45", b6 + [tet_z45]))
    configs.append(("b6+cuboct6", b6 + [cuboct]))
    configs.append(("b6+icosa6", b6 + [icosa]))
    # Sample 6 distinct Peres-33 4-outcome POVMs
    for pi in range(0, len(p4_list), max(1, len(p4_list) // 6)):
        configs.append((f"b6+p4_{pi}", b6 + [p4_list[pi][1]]))

    # m = 8 (target_44 = 5, target_48_real = 6!)
    configs.append(("b6+tet0+tet_z45", b6 + [tet0, tet_z45]))
    configs.append(("b6+tet0+cuboct6", b6 + [tet0, cuboct]))
    configs.append(("b6+tet0+icosa6", b6 + [tet0, icosa]))
    configs.append(("b6+tet_x45+tet_y45", b6 + [tet_x45, tet_y45]))
    configs.append(("b6+tet0+bis1", b6 + [tet0, onb(1)]))
    configs.append(("b6+tet0+p7_0(I3)", b6 + [tet0, onb(0)]))
    configs.append(("b6+tet0+p7_10", b6 + [tet0, onb(10)]))
    configs.append(("b6+cuboct6+p7_0", b6 + [cuboct, onb(0)]))
    configs.append(("b6+cuboct6+p7_10", b6 + [cuboct, onb(10)]))
    configs.append(("b6+tet0+tet_z30", b6 + [tet0, [rot_axis(2, math.pi / 6) @ v for v in tet0]]))
    for pi in (0, 3, 6, 9, 12, 15, 18, 24, 30):
        if pi < len(p4_list):
            configs.append((f"b6+tet0+p4_{pi}", b6 + [tet0, p4_list[pi][1]]))

    # m = 9 (target_44 = 4, target_48_real = 5!)
    configs.append(("b6+tet0+tet_x45+tet_y45", b6 + [tet0, tet_x45, tet_y45]))
    configs.append(("b6+tet_x45+tet_y45+tet_z45", b6 + [tet_x45, tet_y45, tet_z45]))
    configs.append(("b6+tet0+bis1+bis4", b6 + [tet0, onb(1), onb(4)]))
    configs.append(("b6+tet0+I3+p7_10", b6 + [tet0, onb(0), onb(10)]))
    configs.append(("b6+tet0+p7_10+p7_11", b6 + [tet0, onb(10), onb(11)]))
    configs.append(("b6+tet0+p7_10+p7_13", b6 + [tet0, onb(10), onb(13)]))
    configs.append(("b6+tet0+cuboct6+I3", b6 + [tet0, cuboct, onb(0)]))
    configs.append(("b6+tet0+tet_z45+I3", b6 + [tet0, tet_z45, onb(0)]))
    configs.append(("b6+tet0+p4_0+p4_12", b6 + [tet0, p4_list[0][1], p4_list[12][1]]))
    configs.append(("b6+bis1+bis4+bis7(rev9)", b6 + [onb(1), onb(4), onb(7)]))

    # m = 10 (target_44 = 4, target_48_real = 4!)
    configs.append(("b6+tet0+tet_x45+tet_y45+tet_z45", b6 + [tet0, tet_x45, tet_y45, tet_z45]))
    configs.append(("b6+tet0+bis1+bis4+bis7", b6 + [tet0, onb(1), onb(4), onb(7)]))
    configs.append(("b6+tet0+I3+p7_10+p7_11", b6 + [tet0, onb(0), onb(10), onb(11)]))
    configs.append(("b6+tet0+p7_10+p7_11+p7_12", b6 + [tet0, onb(10), onb(11), onb(12)]))
    configs.append(("b6+tet0+bis1+bis4+I3", b6 + [tet0, onb(1), onb(4), onb(0)]))
    configs.append(("b6+tet0+tet_z45+p7_10+p7_11", b6 + [tet0, tet_z45, onb(10), onb(11)]))

    # m = 11 (target_44 = 4, target_48_real = 4!)
    configs.append(("b6+tet0+bis147+I3", b6 + [tet0, onb(1), onb(4), onb(7), onb(0)]))
    configs.append(("b6+tet0+bis147+p7_10", b6 + [tet0, onb(1), onb(4), onb(7), onb(10)]))
    configs.append(("b6+tet0+I3+p7_10+p7_11+p7_12", b6 + [tet0, onb(0), onb(10), onb(11), onb(12)]))
    configs.append(("b6+tet0+p7_10+11+12+13", b6 + [tet0, onb(10), onb(11), onb(12), onb(13)]))
    configs.append(("b6+tet0+tet_xyz45+I3", b6 + [tet0, tet_x45, tet_y45, tet_z45, onb(0)]))

    # Also test p7 + extra tetrahedron POVMs (m = 8, 9)!
    p7 = [onb(bi) for bi in p7_idx]
    configs.append(("p7+tet0", p7 + [tet0]))
    configs.append(("p7+cuboct6", p7 + [cuboct]))
    configs.append(("p7+tet_z45", p7 + [tet_z45]))
    configs.append(("p7+tet0+tet_z45", p7 + [tet0, tet_z45]))
    configs.append(("p7+tet0+b2", p7 + [tet0, onb(2)]))
    configs.append(("p7+tet0+b2+b5", p7 + [tet0, onb(2), onb(5)]))

    print(f"=== Screening {len(configs)} real b6/p7 + polyhedral POVM configs (m=7..11) ===", flush=True)
    rows = []
    for i, (lbl, sv) in enumerate(configs):
        r = eval_cfg(lbl, sv, len(sv), probe_nm=4, seed=100 + i)
        rows.append(r)
        if r["alarm_44"] or r["alarm_48_real"] or r.get("best_prod_ub") in (45, 46, 47, 48, 49):
            print(f"  *** HIT {lbl:32s} m={r['m']} nw={r['nw']} lb={r.get('best_lb')} lp={r.get('lp_restricted')} "
                  f"milp={r.get('milp_ub')} prod={r.get('best_prod_ub')} a44={r['alarm_44']} a48={r['alarm_48_real']}", flush=True)
        else:
            print(f"  [ok] {lbl:32s} m={r['m']} {r['w_status']:9s} nw={r['nw']:4d} c={int(r['comp'])} "
                  f"lb={str(r.get('best_lb')):8s} lp={str(r.get('lp_restricted')):7s} milp={str(r.get('milp_ub')):4s} nm={r.get('nm_probed',0)}", flush=True)

    summary = {
        "n_configs": len(rows),
        "n_comp_true": sum(1 for r in rows if r["comp"]),
        "n_comp_false": sum(1 for r in rows if not r["comp"]),
        "n_peres33_4o_povms_found": len(p4_list),
        "n_alarms_44": sum(1 for r in rows if r["alarm_44"]),
        "n_alarms_48_real": sum(1 for r in rows if r["alarm_48_real"]),
        "total_nm_probed": sum(r.get("nm_probed", 0) for r in rows),
        "best_real_products": sorted(
            [(r["best_prod_ub"], r["m"], r["milp_ub"], r["label"]) for r in rows if r.get("best_prod_ub") is not None]
        )[:10],
        "rows": rows,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    op = M6 / "results" / "b6_extensions_sweep_r8w2.json"
    op.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"DONE {op.name}: {len(rows)} cfgs, alarms_44={summary['n_alarms_44']}, "
          f"alarms_48_real={summary['n_alarms_48_real']}, top_prods={summary['best_real_products'][:5]} ({summary['elapsed_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
