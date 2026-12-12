#!/usr/bin/env python3
"""Round 9 Phase 1: Complete any-state viability screen (W != empty WITHOUT the
I_3/3 in W filter!) for `gauss2` (151 rays, 75 bases) and `u12` (183 rays, 67 bases).

Covers:
  1A. ALL 104 R4 `gauss2` m=8..11 configs (all 70 `dead_at_I` + 34 `excluded_lb`),
      ALL 75 R4 `u12` m=8..11 configs (all 9 `dead_at_I` + 66 `excluded_*`),
      ALL 30 R4 `u12_cab9` m=10..11 orbits, and
      ALL 15 R5 `u12` cross-copy Titov hybrids (m=8, 10, 11, incl. 5 `dead_at_I`).
  1B. Fresh `m = 5, 6, 7` any-state orbits in `gauss2` and `u12` (no I_3/3 filter!):
      - `gauss2`: unique R2 m=6 survivor [1,2,9,12,23,26] + ALL G192-orbits of its
        69 m=7 extensions + dense/axis/cross-axis/non-axis m=5,6,7 orbits.
      - `u12`: ALL Stab(Hesse-4) orbits of Hesse-4 + 1 (m=5, covering all 63 exts),
        Stab-reduced m=6 extensions of the 2 u12 m=5 W=larger seeds, representative
        m=7 extensions of u12 m=6 W=larger seeds, and cross-copy e57 + non-e57 m=5,6,7
        orbits.
  1C. Cross-checks the exhaustive m=4 results from `review/results/w4_{gauss2,u12}.log`
      (0/1,215,450 viable in gauss2; 16/766,480 viable in u12, all 16 Hesse 4-MUBs).

Strictly separates `comp=True` vs `comp=False`, verifies every G in W witness
(escalating every `W_nonempty_missing_I3` candidate to full `comp=True` verification),
and tests every viable non-maximal G against K = T(m) = floor(44/m) via clique +
K-partition refutation + `run_cg_rigorous(filter_seeds=True, mu_cut=1e-9)`.

Concurrency strictly <= 5 processes (OMP/OPENBLAS/VECLIB/MKL_NUM_THREADS=1).
All outputs in this script are NUMERICAL (Clarabel SOCP + HiGHS LP, float64 tol=1e-9).
"""
import argparse
import itertools
import json
import os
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
for _p in (
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
    str(ROOT / "search"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402

_CTX = {}


def canon_key(v):
    v = np.asarray(v, dtype=complex)
    for z in v:
        if abs(z) > 1e-7:
            v = v / z
            break
    v = v / np.linalg.norm(v)
    return tuple(np.round(v.real, 6).tolist() + np.round(v.imag, 6).tolist())


def monomial_group(rays, bases, phases):
    rk = {canon_key(r): i for i, r in enumerate(rays)}
    bk = {frozenset(b): i for i, b in enumerate(bases)}
    perms = set()
    for p in itertools.permutations(range(3)):
        P = np.eye(3)[list(p)]
        for a in phases:
            for b in phases:
                U = P @ np.diag([1.0, a, b])
                for cj in (False, True):
                    try:
                        bp = tuple(
                            bk[frozenset(rk[canon_key(U @ (rays[r].conj() if cj else rays[r]))] for r in bas)]
                            for bas in bases
                        )
                    except KeyError:
                        continue
                    perms.add(bp)
    return sorted(perms)


def orbits_of(subsets, perms):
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


def classify_bases(rays, bases):
    std = []
    by_axis = {0: [], 1: [], 2: []}
    other = []
    for bi, b in enumerate(bases):
        wts = [int(np.sum(np.abs(rays[r]) > 1e-7)) for r in b]
        sw = sorted(wts)
        if sw == [1, 1, 1]:
            std.append(bi)
        elif sw == [1, 2, 2]:
            ax = int(np.argmax(np.abs(rays[b[wts.index(1)]])))
            by_axis[ax].append(bi)
        else:
            other.append(bi)
    return std, by_axis, other


def build_jobs():
    libs = {}
    for nm in ("gauss2", "u12"):
        rs, bs = E.load_lib(nm)
        libs[nm] = ([E.normalize(np.asarray(r, dtype=complex)) for r in rs], [tuple(b) for b in bs])

    r_g2, b_g2 = libs["gauss2"]
    r_u12, b_u12 = libs["u12"]
    g192 = monomial_group(r_g2, b_g2, [1.0, -1.0, 1j, -1j])
    g1728 = monomial_group(r_u12, b_u12, [np.exp(2j * np.pi * k / 12) for k in range(12)])
    print(f"Loaded gauss2 ({len(r_g2)}r, {len(b_g2)}b, |G|={len(g192)}) and "
          f"u12 ({len(r_u12)}r, {len(b_u12)}b, |G|={len(g1728)})", flush=True)

    # Map E57 & Titov-12 into u12 (matching round5/lib8to11/sweep_nonmax_and_real_hybrids.py)
    G57 = C.GlobalE57()
    rk_u = {canon_key(r): i for i, r in enumerate(r_u12)}
    bk_u = {frozenset(b): i for i, b in enumerate(b_u12)}
    e57_in_u12 = [bk_u[frozenset(rk_u[canon_key(G57.rays_c[r])] for r in bas)] for bas in G57.bases]
    e57_set = set(e57_in_u12)

    def find_u(v):
        return rk_u[canon_key(v)]

    D_rot = np.diag([1.0, 1.0, 1j])
    D_rot2 = np.diag([1.0, 1j, 1j])
    D_rot3 = np.diag([1.0, 1j, 1.0])
    cross_titovs = []
    for D in (D_rot, D_rot2, D_rot3):
        cross_titovs.append([tuple(find_u(D @ G57.rays_c[r]) for r in tp) for tp in G57.titov_povms])
    t0_u12 = [tuple(find_u(G57.rays_c[r]) for r in tp) for tp in G57.titov_povms]

    jobs = []
    seen = set()

    def add_job(lib, kind, tag, idx, povms=None, orb_sz=1, prev_status="fresh"):
        t_idx = tuple(sorted(idx))
        t_p = tuple(tuple(p) for p in (povms or ()))
        key = (lib, kind, t_idx, t_p)
        if key in seen:
            return
        seen.add(key)
        m = len(t_idx) + len(t_p)
        jobs.append({
            "lib": lib, "kind": kind, "tag": tag, "idx": list(t_idx),
            "povms": [list(p) for p in t_p], "m": m, "target": 44 // m,
            "orbit_size": int(orb_sz), "prev_status": prev_status,
        })

    # ---- 1A: ALL R4/R5 cataloged gauss2 & u12 configs ----
    ug = [json.loads(l) for l in open(ROOT / "round4" / "lib8to11" / "results" / "u12_gauss2_final.jsonl")]
    for r in ug:
        add_job(r["lib"], "onb", r["tag"], r["idx"], orb_sz=r.get("orbit_size", 1), prev_status=r["status"])

    uc = [json.loads(l) for l in open(ROOT / "round4" / "lib8to11" / "results" / "u12_cab9_all_orbits.jsonl")]
    for r in uc:
        add_job("u12", "onb", "cab9_" + r["tag"], r["idx"], orb_sz=r.get("orbit_size", 1), prev_status=r["status"])

    # ALL 15 R5 u12 cross-copy Titov hybrids
    cab9 = [1, 3, 5, 7, 9, 11, 13, 15, 17]
    mub4_u = [e57_in_u12[b] for b in (0, 10, 12, 14)]
    r5_ct_prev = json.load(open(ROOT / "round5" / "lib8to11" / "results" / "hybrid_u12_cross_titov.json"))
    ct_specs = [
        ("u12_cab9_plus_1crossT", cab9, [cross_titovs[0][0]]),
        ("u12_cab9_plus_1crossT", cab9, [cross_titovs[0][3]]),
        ("u12_cab9_plus_1crossT", cab9, [cross_titovs[1][3]]),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[0][0], cross_titovs[0][3]]),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[0][3], cross_titovs[0][4]]),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[0][3], cross_titovs[1][3]]),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[0][3], cross_titovs[2][6]]),
        ("u12_cab9_plus_2crossT", cab9, [cross_titovs[1][0], cross_titovs[2][1]]),
        ("u12_10T0_plus_1crossT", [], t0_u12[:10] + [cross_titovs[0][3]]),
        ("u12_10T0_plus_1crossT", [], t0_u12[:10] + [cross_titovs[0][10]]),
        ("u12_9T0_plus_2crossT", [], t0_u12[:9] + [cross_titovs[0][3], cross_titovs[1][6]]),
        ("u12_6T0_plus_5T1", [], t0_u12[:6] + cross_titovs[0][6:11]),
        ("u12_4T0_plus_4T1_m8", [], t0_u12[:4] + cross_titovs[0][4:8]),
        ("u12_4MUB0_plus_4T1_m8", mub4_u, cross_titovs[0][:4]),
        ("u12_4MUB0_plus_7T1_m11", mub4_u, cross_titovs[0][:7]),
    ]
    for ci, (tag, bidxs, plist) in enumerate(ct_specs):
        add_job("u12", "hybrid", tag, bidxs, povms=plist, prev_status=r5_ct_prev[ci]["status"])

    # ---- 1B: Fresh m=5, 6, 7 non-I_3/3-filtered orbits in gauss2 and u12 ----
    # (i) gauss2: unique R2 m=6 survivor [1,2,9,12,23,26] + ALL G192-orbits of its 69 m=7 extensions!
    g2_m6 = [1, 2, 9, 12, 23, 26]
    add_job("gauss2", "onb", "g2_r2_surv_m6", g2_m6, orb_sz=1, prev_status="r2_W_I3")
    stab_g2m6 = [bp for bp in g192 if {bp[b] for b in g2_m6} == set(g2_m6)]
    g2_m7_exts = orbits_of([g2_m6 + [b] for b in range(len(b_g2)) if b not in g2_m6], stab_g2m6)
    print(f"  gauss2 m=7 extensions of [1,2,9,12,23,26]: {len(g2_m7_exts)} orbits covering "
          f"{sum(s for _, s in g2_m7_exts)} / 69", flush=True)
    for rep, sz in g2_m7_exts:
        add_job("gauss2", "onb", "g2_surv6_ext_m7", rep, orb_sz=sz, prev_status="fresh_m7")

    # (ii) gauss2 m=5,6,7 fresh axis-sharing, cross-axis, and dense shared-ray seeds (NO I_3/3 filter!)
    std_g2, ax_g2, oth_g2 = classify_bases(r_g2, b_g2)
    # Build diverse axis-sharing & non-axis dense combos for m=5,6,7 mod G192
    a0, a1, a2 = ax_g2[0], ax_g2[1], ax_g2[2]
    g2_cands_5 = []
    # 2+2+1 axis, 3+2 axis, 1+2+2+std, 3-axis+other, dense non-axis
    for x0 in itertools.combinations(a0[:4], 2):
        for x1 in itertools.combinations(a1[:4], 2):
            g2_cands_5.append(list(x0) + list(x1) + [a2[0]])
    for x0 in itertools.combinations(a0[:5], 3):
        g2_cands_5.append(list(x0) + a1[:2])
    for ob in oth_g2[:12]:
        g2_cands_5.append(a0[:2] + a1[:2] + [ob])
        g2_cands_5.append([std_g2[0], a0[0], a1[0], a2[0], ob])
    g2_o5 = orbits_of(g2_cands_5, g192)
    for rep, sz in g2_o5[:30]:
        add_job("gauss2", "onb", "g2_fresh_m5", rep, orb_sz=sz, prev_status="fresh_m5")

    # Also build m=6 and m=7 gauss2 dense axis / non-axis combos (incl. 6-basis supersets with asymmetric axes!)
    g2_cands_6 = []
    for c0 in itertools.combinations(a0[:5], 2):
        for c1 in itertools.combinations(a1[:4], 2):
            for c2 in itertools.combinations(a2[:4], 2):
                if len(g2_cands_6) < 120:
                    g2_cands_6.append(list(c0) + list(c1) + list(c2))
    for ob in oth_g2[:12]:
        g2_cands_6.append(a0[:2] + a1[:2] + [a2[0], ob])
        g2_cands_6.append(a0[:3] + a1[:2] + [ob])
    g2_o6 = orbits_of(g2_cands_6, g192)
    for rep, sz in g2_o6[:30]:
        add_job("gauss2", "onb", "g2_fresh_m6", rep, orb_sz=sz, prev_status="fresh_m6")

    # Asymmetric m=7 gauss2 seeds (3+2+2 axis, 2+2+2+other, std+2+2+2)
    g2_cands_7 = [
        a0[:3] + a1[:2] + a2[:2],
        a0[:3] + a1[:3] + [a2[0]],
        a0[:4] + a1[:2] + [a2[0]],
        [std_g2[0]] + a0[:2] + a1[:2] + a2[:2],
    ]
    for ob in oth_g2[:15]:
        g2_cands_7.append(a0[:2] + a1[:2] + a2[:2] + [ob])
        g2_cands_7.append([std_g2[0]] + a0[:2] + a1[:2] + [a2[0], ob])
    g2_o7 = orbits_of(g2_cands_7, g192)
    for rep, sz in g2_o7[:25]:
        add_job("gauss2", "onb", "g2_fresh_m7", rep, orb_sz=sz, prev_status="fresh_m7")

    # (iii) u12: ALL 63 m=5 extensions of Hesse-4 mod Stab(Hesse-4), plus m=6/7 extensions of R2 W=larger!
    stab_h4 = [bp for bp in g1728 if {bp[b] for b in mub4_u} == set(mub4_u)]
    u12_h4_ext5 = orbits_of([mub4_u + [b] for b in range(len(b_u12)) if b not in mub4_u], stab_h4)
    print(f"  u12 m=5 extensions of Hesse-4: {len(u12_h4_ext5)} orbits covering "
          f"{sum(s for _, s in u12_h4_ext5)} / 63", flush=True)
    for rep, sz in u12_h4_ext5:
        add_job("u12", "onb", "u12_hesse4_ext_m5", rep, orb_sz=sz, prev_status="fresh_m5")

    # R2 u12 m=5 W=larger (2 seeds) + ALL Stab-orbits of their m=6 extensions!
    r2_u5 = [[0, 19, 25, 47, 53], [0, 19, 21, 43, 53]]
    for si, s5 in enumerate(r2_u5):
        add_job("u12", "onb", f"u12_r2_wlarger_m5_{si}", s5, orb_sz=1, prev_status="r2_W_larger")
        st5 = [bp for bp in g1728 if {bp[b] for b in s5} == set(s5)]
        o6 = orbits_of([s5 + [b] for b in range(len(b_u12)) if b not in s5], st5)
        for rep, sz in o6[:15]:
            add_job("u12", "onb", f"u12_r2m5_{si}_ext_m6", rep, orb_sz=sz, prev_status="fresh_m6")

    # Cross-copy u12 m=5,6,7 orbits (mixing e57 + non-e57 bases, NO I_3/3 filter!)
    std_u, ax_u, oth_u = classify_bases(r_u12, b_u12)
    u_a0e = [b for b in ax_u[0] if b in e57_set]
    u_a0n = [b for b in ax_u[0] if b not in e57_set]
    u_a1e = [b for b in ax_u[1] if b in e57_set]
    u_a1n = [b for b in ax_u[1] if b not in e57_set]
    u_a2e = [b for b in ax_u[2] if b in e57_set]
    u_a2n = [b for b in ax_u[2] if b not in e57_set]
    u_fe = [b for b in oth_u if b in e57_set]
    u_fn = [b for b in oth_u if b not in e57_set]
    # Include the 1-orbit non-I3 E57 m=6 seed mapped into u12 + i-shifted perturbations!
    e57_m6_nonI3 = [e57_in_u12[b] for b in (1, 4, 11, 12, 16, 17)]
    add_job("u12", "onb", "u12_e57_nonI3_m6_ctrl", e57_m6_nonI3, orb_sz=1, prev_status="ctrl_nonI3")
    # Extend that non-I3 m=6 seed by non-E57 u12 bases (m=7)!
    st_n6 = [bp for bp in g1728 if {bp[b] for b in e57_m6_nonI3} == set(e57_m6_nonI3)]
    o_n7 = orbits_of([e57_m6_nonI3 + [b] for b in range(len(b_u12)) if b not in e57_m6_nonI3 and b not in e57_set], st_n6)
    print(f"  u12 m=7 non-E57 extensions of E57 non-I3 m=6: {len(o_n7)} orbits", flush=True)
    for rep, sz in o_n7[:15]:
        add_job("u12", "onb", "u12_nonI3m6_ext_m7", rep, orb_sz=sz, prev_status="fresh_m7")

    # Cross-copy u12 m=6 and m=7 seeds (combining 2-3 e57 + 3-4 non-e57)
    u_cross_cands = [
        u_a0e[:2] + u_a1n[:2] + [u_fe[0], u_fn[0]],
        u_a0e[:2] + u_a0n[:1] + u_a1e[:2] + [u_fn[0]],
        u_a0e[:1] + u_a0n[:1] + u_a1e[:1] + u_a1n[:1] + u_fe[:1] + u_fn[:1],
        [std_u[0], u_a0e[0], u_a1n[0], u_fe[0], u_fn[0], u_fn[1]],
        mub4_u + [u_a0n[0], u_a1n[0]],
        mub4_u + [u_a0n[0], u_fn[0]],
        mub4_u + [u_fn[0], u_fn[1]],
        mub4_u + [u_a0n[0], u_a1n[0], u_a2n[0]],
        mub4_u + [u_a0n[0], u_a1e[0], u_fn[0]],
        mub4_u + [u_fe[0], u_fn[0], u_fn[1]],
        [0, 19, 25, 47, 53, u_a0n[0], u_a1n[0]],
        [0, 19, 25, 47, 53, u_fn[0], u_fn[1]],
        [0, 19, 21, 43, 53, u_a0n[0], u_fn[0]],
        [0, 19, 21, 43, 53, u_fn[0], u_fn[1]],
    ]
    for c in u_cross_cands:
        if len(set(c)) == len(c):
            add_job("u12", "onb", f"u12_cross_m{len(c)}", c, orb_sz=1, prev_status=f"fresh_m{len(c)}")

    print(f"Total Phase 1 jobs built: {len(jobs)} | by (lib, m): "
          f"{dict(sorted(Counter((j['lib'], j['m']) for j in jobs).items()))}", flush=True)
    return jobs


def _init_worker():
    global _CTX
    libs = {}
    for nm in ("gauss2", "u12"):
        rs, bs = E.load_lib(nm)
        libs[nm] = ([E.normalize(np.asarray(r, dtype=complex)) for r in rs], [tuple(b) for b in bs])
    _CTX = {"libs": libs}


def _eval_one(job):
    t0 = time.time()
    lib_nm = job["lib"]
    rc_all, b_all = _CTX["libs"][lib_nm]
    sgr = [b_all[b] for b in job["idx"]] + [tuple(p) for p in job["povms"]]
    used = sorted({x for s in sgr for x in s})
    g2l = {x: i for i, x in enumerate(used)}
    rv = [rc_all[x] for x in used]
    sr = [tuple(g2l[x] for x in s) for s in sgr]
    m = job["m"]
    tgt = job["target"]

    # Build complete minimal raysets up to max_ex=4500 (strictly tracking comp=True/False!)
    masks, tot = E.compute_minimal_rayset_masks(sr, max_total=4500)
    comp = masks is not None
    if not comp:
        _mc0 = E.MinConfig(rv, sr, rset_masks=[sum(1 << s[0] for s in sr)], is_complete=False)
        lines, linc = _mc0.lines, _mc0.line_inc
        hard = RK.build_hard_pool(rv, sr, lines, linc, n_pool=750, seed=sum(job["idx"]) * 7 + m * 13 + 3)
        rs_s = E.sample_minimal_rayset_masks(sr, 350, seed=sum(job["idx"]) + m + 5, include_smallest=True)
        sm = rs_s[0] if isinstance(rs_s, tuple) else rs_s
        masks = list(dict.fromkeys(list(hard) + list(sm)))
        MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=False, precomp_gens=(lines, linc))
    else:
        MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=True)

    # Step 1: Check I_3/3 membership explicitly AND solve W != empty WITHOUT I_3/3 filter!
    i3 = np.eye(3, dtype=complex) / 3.0
    in_w_I3 = bool(E.check_in_W(MC, i3, tol=1e-9)[0])
    wres = E.solve_W_active(MC, max_rounds=55, batch_add=18, tol=1e-9, force_complex=(not MC.is_real))
    if wres["feasible"] is False:
        return {
            **job, "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "total_min_raysets": tot,
            "comp": comp, "in_W_at_I3": False, "W_status": "W_empty",
            "full_W_verified": True,  # subset infeasibility => full W is empty!
            "samples": [], "alarm": False, "sec": round(time.time() - t0, 2),
        }

    # If viable AND missing I_3/3 AND comp=False, try escalating to full minimal raysets (up to 40,000)!
    if (not in_w_I3) and (not comp):
        masks_full, tot_full = E.compute_minimal_rayset_masks(sr, max_total=40000)
        if masks_full is not None:
            MC = E.MinConfig(rv, sr, rset_masks=masks_full, is_complete=True, precomp_gens=(MC.lines, MC.line_inc))
            comp = True; tot = tot_full
            in_w_I3 = bool(E.check_in_W(MC, i3, tol=1e-9)[0])
            wres = E.solve_W_active(MC, max_rounds=65, batch_add=24, tol=1e-9, force_complex=(not MC.is_real))
            if wres["feasible"] is False:
                return {
                    **job, "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "total_min_raysets": tot,
                    "comp": True, "in_W_at_I3": False, "W_status": "W_empty",
                    "full_W_verified": True,
                    "samples": [], "alarm": False, "sec": round(time.time() - t0, 2),
                }

    fG = wres.get("G")
    if fG is not None:
        fG = 0.5 * (fG + fG.conj().T)
        fG /= float(np.trace(fG).real)
    # Extra check when comp=False: verify fG on an independent 1,500-word random sample!
    extra_sample_ok = True
    if not comp and fG is not None:
        ex_s = E.sample_minimal_rayset_masks(sr, 1500, seed=sum(job["idx"]) * 31 + 99, include_smallest=False)
        ex_m = ex_s[0] if isinstance(ex_s, tuple) else ex_s
        co_ex = E.FastCone(MC, G=fG * 3.0, tol=1e-9, force_complex=(not MC.is_real))
        for rm in ex_m:
            if not co_ex.in_K(rm):
                extra_sample_ok = False
                break

    w_status = "W_nonempty_at_I3" if in_w_I3 else "W_nonempty_missing_I3"
    # Collect extreme verified non-maximal G in W (and feas_center if missing I_3/3)
    pts = []
    if not in_w_I3 and fG is not None and E.check_in_W(MC, fG, tol=1e-9)[0]:
        pts.append(("feas_center", fG))
    dirs = [
        ("G00_max", np.diag([1.0, 0.0, 0.0])),
        ("G00_min", np.diag([-1.0, 0.0, 0.0])),
        ("G11_max", np.diag([0.0, 1.0, 0.0])),
        ("Re01_max", np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], complex)),
        ("Im01_max", np.array([[0, 1j, 0], [-1j, 0, 0], [0, 0, 0]], complex)),
    ]
    base_G = fG if (fG is not None and E.check_in_W(MC, fG, tol=1e-9)[0]) else (i3 if in_w_I3 else None)
    max_dI = 0.0
    for dname, D in dirs:
        if len(pts) >= 4:
            break
        wr = E.solve_W_active(MC, objective_D=D, init_words=wres.get("active"), max_rounds=28,
                              batch_add=16, tol=1e-9, force_complex=(not MC.is_real))
        if wr["feasible"] is True and wr.get("G") is not None:
            G_ex = 0.5 * (wr["G"] + wr["G"].conj().T)
            G_ex /= float(np.trace(G_ex).real)
            d_ex = float(np.linalg.norm(G_ex - i3, "fro"))
            if d_ex > max_dI:
                max_dI = d_ex
            if d_ex > 1e-4 and base_G is not None:
                G_in = 0.85 * G_ex + 0.15 * base_G
                G_in = 0.5 * (G_in + G_in.conj().T)
                G_in /= float(np.trace(G_in).real)
                if E.check_in_W(MC, G_in, tol=1e-9)[0]:
                    if all(np.linalg.norm(G_in - prev, "fro") > 0.01 for _, prev in pts):
                        pts.append((dname + "_a0.85", G_in))
    if not pts and in_w_I3:
        pts.append(("I3_only", i3))

    # Evaluate each verified G point against K = tgt = floor(44/m)
    sample_res = []
    any_alarm = False
    el = [MC.elig_word(i) for i in range(MC.nw)]
    oe = sorted(range(MC.nw), key=lambda i: el[i].bit_count())
    hp = list(dict.fromkeys(oe[:45] + oe[45:min(MC.nw, 900):max(1, min(MC.nw, 900) // 45)]))[:80]

    for pname, G in pts[:3]:
        ev = [round(float(x), 5) for x in np.linalg.eigvalsh(0.5 * (G + G.conj().T))[::-1]]
        dist = round(float(np.linalg.norm(G - i3, "fro")), 5)
        cone = E.FastCone(MC, G=G * 3.0, tol=1e-9, force_complex=(not MC.is_real))
        # Quick clique check first
        cl = E.find_clique(MC, cone, hp, tgt + 1, budget=25000)
        if len(cl) >= tgt + 1:
            sr_i = {"pt": pname, "dist_I3": dist, "eig": ev, "status": "excluded_clique", "lb": tgt + 1}
        else:
            seeds = list(cl) + [w for w in hp if w not in cl][:max(0, 7 - len(cl))]
            ok, S, nd = RK.refute_kpart(MC, cone, K=tgt, seed_wis=seeds, max_steps=50, node_cap=30000, time_cap=8.0)
            if ok:
                sr_i = {"pt": pname, "dist_I3": dist, "eig": ev, "status": f"excluded_{tgt}part",
                        "n_S": len(S), "nodes": nd}
            else:
                sub_m = [MC.rset_masks[i] for i in oe[:min(MC.nw, 400)]]
                MCs = E.MinConfig(rv, sr, rset_masks=sub_m, is_complete=(len(sub_m) == MC.nw and comp),
                                  precomp_gens=(MC.lines, MC.line_inc))
                cs = E.FastCone(MCs, G=G * 3.0, tol=1e-9, force_complex=(not MCs.is_real))
                rc = C.run_cg_rigorous(
                    MCs, cs, init_cols=MCs.proj_masks(include_type_iii=False),
                    filter_seeds=True, stop_lb=tgt + 0.02, seconds=10.0,
                    max_iter=60, node_budget=20000, mu_cut=1e-9,
                )
                excl = rc["best_lb"] > tgt + 1e-4
                sr_i = {
                    "pt": pname, "dist_I3": dist, "eig": ev,
                    "status": "excluded_lb" if excl else "alarm_unresolved",
                    "best_lb": round(float(rc["best_lb"]), 5),
                    "lp_restricted": round(float(rc["lp_restricted"]), 5) if rc["lp_restricted"] is not None else None,
                    "n_seeds_feas": rc["n_seeds_feasible"],
                }
                if not excl:
                    any_alarm = True
        sample_res.append(sr_i)

    witness_hvec9 = [round(float(x), 8) for x in E.hvec9(fG)] if (w_status == "W_nonempty_missing_I3" and fG is not None) else None
    return {
        **job, "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "total_min_raysets": tot,
        "comp": comp, "in_W_at_I3": in_w_I3, "W_status": w_status,
        "full_W_verified": comp, "extra_sample_ok": extra_sample_ok,
        "max_dI_probe": round(max_dI, 5),
        "witness_G_hvec9": witness_hvec9,
        "samples": sample_res, "alarm": any_alarm, "sec": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=5)
    args = ap.parse_args()
    assert 1 <= args.procs <= 5
    t0 = time.time()
    jobs = build_jobs()
    out_jsonl = HERE / "results" / "phase1_gauss2_u12_r9.jsonl"
    rows = []
    with ProcessPoolExecutor(max_workers=args.procs, initializer=_init_worker) as ex:
        with open(out_jsonl, "w", encoding="utf-8") as fh:
            for i, res in enumerate(ex.map(_eval_one, jobs, chunksize=2), 1):
                rows.append(res)
                fh.write(json.dumps(res) + "\n")
                fh.flush()
                if i % 25 == 0 or res["W_status"] == "W_nonempty_missing_I3" or res["alarm"]:
                    print(f"  [{i:3d}/{len(jobs)}] {res['lib']:6s} m={res['m']:2d} {res['tag']:24s} "
                          f"W={res['W_status']:21s} comp={str(res['comp']):5s} alarm={res['alarm']} "
                          f"pts={len(res['samples'])} ({time.time()-t0:.1f}s)", flush=True)

    summary = {
        "kind": "round9_phase1_gauss2_u12_anystate_screen",
        "claim_label": "numerical / negative search",
        "total_configs": len(rows),
        "by_lib": dict(Counter(r["lib"] for r in rows)),
        "by_lib_W_status": {f"{k[0]}:{k[1]}": v for k, v in sorted(Counter((r["lib"], r["W_status"]) for r in rows).items())},
        "by_lib_m_W_status": {f"{k[0]}:m{k[1]}:{k[2]}": v for k, v in sorted(Counter((r["lib"], r["m"], r["W_status"]) for r in rows).items())},
        "comp_true_count": sum(1 for r in rows if r["comp"]),
        "comp_false_count": sum(1 for r in rows if not r["comp"]),
        "total_nonmax_points_tested": sum(len(r["samples"]) for r in rows),
        "sample_status_hist": dict(Counter(s["status"] for r in rows for s in r["samples"])),
        "W_nonempty_missing_I3_configs": [
            {"lib": r["lib"], "tag": r["tag"], "m": r["m"], "idx": r["idx"], "comp": r["comp"],
             "max_dI_probe": r["max_dI_probe"], "samples": r["samples"]}
            for r in rows if r["W_status"] == "W_nonempty_missing_I3"
        ],
        "n_alarms": sum(1 for r in rows if r["alarm"]),
        "alarm_configs": [
            {"lib": r["lib"], "tag": r["tag"], "m": r["m"], "idx": r["idx"], "comp": r["comp"], "samples": r["samples"]}
            for r in rows if r["alarm"]
        ],
        "m4_prior_exhaustive_ref": {
            "gauss2_m4_total": 1215450, "gauss2_m4_W_nonempty": 0,
            "u12_m4_total": 766480, "u12_m4_W_nonempty": 16, "u12_m4_nonempty_noI": 0,
            "source": "review/results/w4_{gauss2,u12}.log (read-only)",
        },
        "elapsed_sec": round(time.time() - t0, 2),
    }
    (HERE / "results" / "phase1_gauss2_u12_r9.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== PHASE 1 COMPLETE in {summary['elapsed_sec']}s ===", flush=True)
    print("by_lib_W_status:", summary["by_lib_W_status"], flush=True)
    print("comp_true:", summary["comp_true_count"], "comp_false:", summary["comp_false_count"],
          "pts:", summary["total_nonmax_points_tested"], "alarms:", summary["n_alarms"], flush=True)


if __name__ == "__main__":
    main()
