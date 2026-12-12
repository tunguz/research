#!/usr/bin/env python3
"""Round 8 Priority #3, #4, & #5 screening against ARBITRARY finite complex
(non-projective!) Bob POVMs at G = I_3/3 (with W_empty detection + non-maximal
G screening for dead_at_I_live_W and top/flagship tuples!).

Coverage:
  Priority #3 (Generalized Fourier & extensions):
    - ALL 7 Fourier-7 (`F7 = {I_3, diag(1,1,zeta^b) F : b=0..5}`) drop-1 subsets (m=6 vs K=7!)
    - EXHAUSTIVE `Cabello5 + 1` (m=6 vs K=7!):
        * ALL 17 remaining E57 bases
        * ALL distinct `diag(1, z_q^a, z_q^b) F` over q in {6, 12, 18} (and {3, 4, 5, 8, 9, 10})
    - Single-axis `F7`-type families `{I_3, diag(1, 1, z_q^{b_k}) F}` (all possess 3
      incidence-m special lines + 4-outcome trine+e_2 POVM!) across q in {3..10,12,14,15,18,24}
    - Multi-phase Fourier `{I_3, diag(1, z_q^{a_k}, z_q^{b_k}) F}` across
      q in {3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18} for m=5, 6, 7
    - All `mubF6` (q=6) non-equivalent m=5,6,7 arithmetic / dense-incidence seeds + `mubF12`
  Priority #4 (Additional cyclotomic / root-system libraries):
    - `sqrt3_real`, `u8`, `u10`, `u12`, `u15`, `u18`, `Z[zeta_8]`, `Z[zeta_12]`, `Z[phi, i]`,
      `gauss2`, `Plastic_k11_clos`
  Priority #5 (Hybrid NON-PROJECTIVE Alice POVMs at m = 5, 6, 7!):
    - `real2` bases + `{P9, P10}` (8-outcome POVMs from `followup/real-analogue-game.json`)
    - `E57` bases + `Titov-12` 4-outcome Hesse POVMs at m=5, 6 (incl. Cab5+1T, 4MUB+1T/2T, 5T, 6T)
    - `F7` subsets + 4-outcome `trine+e_2` POVM at m=5, 6, 7
    - `Peres-33` bases + ALL exact in-library rank-1 4-outcome real splits at m=5, 6, 7!

Concurrency capped at <= 6 processes. Writes:
  - `results/hunt_p345_r8.jsonl`
  - `results/hunt_p345_r8.json`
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
from multiprocessing import Pool
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R8 = Path(__file__).resolve().parent
ROOT = R8.parents[1]
sys.path.insert(0, str(R8))
sys.path.insert(0, str(ROOT / "round5" / "proj13"))
sys.path.insert(0, str(ROOT / "round5" / "lib8to11"))

import povm_core_r8 as PC  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402
import e57_exact_core as C  # noqa: E402

TARGET_T = {5: 8, 6: 7, 7: 6}
W3 = np.exp(2j * np.pi / 3.0)
F_MAT = np.array([[1, 1, 1], [1, W3, W3**2], [1, W3**2, W3]], dtype=complex) / math.sqrt(3.0)
I3_MAT = np.eye(3, dtype=complex)


def diag_F(a, b, q):
    z = np.exp(2j * np.pi / q)
    return (np.diag([1.0, z**a, z**b]) @ F_MAT).T  # rows = unit rays


def same_basis(B1, B2, tol=1e-8):
    ov = np.abs(np.asarray(B1) @ np.asarray(B2).conj().T)
    return bool(np.all(np.max(ov, axis=1) > 1.0 - tol) and np.all(np.max(ov, axis=0) > 1.0 - tol))


def basis_canon_key(B, scale=10**5):
    rk = []
    for row in B:
        v = np.asarray(row, dtype=complex)
        v = v / np.linalg.norm(v)
        for z in v:
            if abs(z) > 1e-6:
                v = v * (abs(z) / z)
                break
        rk.append(tuple(int(round(x * scale)) for c in v for x in (c.real, c.imag)))
    return tuple(sorted(rk))


def find_inlib_4outcome_povms(V, tol=1e-8, max_out=24):
    """Discover exact rank-1 4-outcome POVMs {u, a1, a2, a3} inside real ray set V
    with w_0=1 on u and w_1, w_2, w_3 > 0 summing to I_3 - |u><u|."""
    R = len(V)
    Vr = np.real(V)
    ov = np.abs(Vr @ Vr.T)
    found = []
    seen = set()
    for u_i in range(R):
        u = Vr[u_i]
        perp_rs = [j for j in range(R) if j != u_i and ov[u_i, j] < tol]
        if len(perp_rs) < 3:
            continue
        # Orthonormal frame in u^perp
        _, _, vh = np.linalg.svd(u[None, :])
        e1, e2 = vh[1], vh[2]
        # Bloch vectors (cos 2t, sin 2t) for rays in u^perp
        bl = {}
        for j in perp_rs:
            x, y = float(np.dot(Vr[j], e1)), float(np.dot(Vr[j], e2))
            bl[j] = np.array([x*x - y*y, 2.0*x*y], dtype=float)
        for a, b, c in itertools.combinations(perp_rs, 3):
            key = (u_i, a, b, c)
            if key in seen:
                continue
            M = np.vstack([np.array([bl[a], bl[b], bl[c]]).T, np.ones(3)])
            if abs(np.linalg.det(M)) < 1e-6:
                continue
            w = np.linalg.solve(M, np.array([0.0, 0.0, 2.0]))
            if np.all(w > 1e-4):
                tot = (np.outer(u, u) + w[0]*np.outer(Vr[a], Vr[a])
                       + w[1]*np.outer(Vr[b], Vr[b]) + w[2]*np.outer(Vr[c], Vr[c]))
                if np.max(np.abs(tot - np.eye(3))) < 1e-10:
                    seen.add(key)
                    found.append((key, [1.0, float(w[0]), float(w[1]), float(w[2])]))
                    if len(found) >= max_out:
                        return found
    return found


def _eval_vec_task(task):
    """Evaluate a task carrying explicit setting vector arrays (list of (k_x, 3) complex arrays)."""
    family, priority, m, label, s_vecs, cg_sec, always_cg, exact_lp, nm_dirs, max_ex, seed = task
    dvecs, sridx = PC.dedup_setting_rays(s_vecs, tol=1e-8)
    tgt = TARGET_T[m]
    res = PC.screen_config_full(
        dvecs, sridx, target_T=tgt, max_exact=max_ex,
        cg_sec=cg_sec, always_cg=always_cg, exact_lp=exact_lp,
        probe_nonmax=nm_dirs, seed=seed, escalate_sec=22.0,
    )
    res.update({
        "family": family, "priority": priority, "label": label,
        "outcome_profile": [len(s) for s in s_vecs],
    })
    if not res["alarm"]:
        res["nonmax_details"] = [
            {k: x[k] for k in ("method", "excluded", "alarm", "best_lb", "dist_I", "eig", "clique_size", "kpart_refuted") if k in x}
            for x in res["nonmax_details"]
        ]
    return res


def _fast_inc_score(s_vecs):
    dvecs, _ = PC.dedup_setting_rays(s_vecs, tol=1e-8)
    _, linc = PC.E.build_generators(dvecs, tol=1e-8)
    ge3 = sum(1 for x in linc if x.bit_count() >= 3)
    ge4 = sum(1 for x in linc if x.bit_count() >= 4)
    mx = max((x.bit_count() for x in linc), default=0)
    return (ge4, ge3, mx, len(dvecs))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()
    assert 1 <= args.procs <= 6, "Concurrency cap <= 6!"
    t0 = time.time()
    rng = random.Random(20261209)

    G57 = C.GlobalE57()
    e57_vecs = [np.asarray(v, dtype=complex) / np.linalg.norm(v) for v in G57.rays_c]
    e57_bases_v = [np.array([e57_vecs[r] for r in bas], dtype=complex) for bas in G57.bases]
    titov_v = [np.array([e57_vecs[r] for r in tp], dtype=complex) for tp in G57.titov_povms]

    tasks = []
    meta = {"P3": {}, "P4": {}, "P5": {}}

    # ==================== PRIORITY #3: GENERALIZED FOURIER ====================
    print("=== Building Priority #3 (Generalized Fourier, F7 drop-1, Cabello5+1) ===", flush=True)
    # 3a. ALL 7 Fourier-7 drop-1 subsets (m=6 vs K=7!) — exact_lp + 10 non-max probes each!
    f7_bases = [I3_MAT] + [diag_F(0, b, 6) for b in range(6)]
    f7_names = ["I3"] + [f"D(0,{b})F" for b in range(6)]
    for drop_i in range(7):
        sub = [f7_bases[k] for k in range(7) if k != drop_i]
        tasks.append(("F7_drop1", "P3", 6, f"drop_{f7_names[drop_i]}", sub,
                      20.0, True, False, 10, 8500, 100 + drop_i))
    meta["P3"]["F7_drop1"] = {"exhaustive": True, "count": 7, "m": 6, "target_T": 7}

    # Also test all C(7, 5) = 21 F7 drop-2 subsets (m=5 vs K=8)! (Only 21!)
    for pair in itertools.combinations(range(7), 2):
        sub = [f7_bases[k] for k in range(7) if k not in pair]
        tasks.append(("F7_drop2", "P3", 5, f"drop_{pair[0]}_{pair[1]}", sub,
                      6.0, (pair in ((0, 1), (1, 2), (1, 4))), False, (6 if pair == (0, 1) else 0),
                      8500, 150 + pair[0]*10 + pair[1]))
    meta["P3"]["F7_drop2"] = {"exhaustive": True, "count": 21, "m": 5, "target_T": 8}

    # 3b. EXHAUSTIVE Cabello5 + 1 in E57 (all 17 remaining bases, m=6 vs K=7!)
    cab5_idx = (0, 10, 13, 18, 21)
    cab5_v = [e57_bases_v[i] for i in cab5_idx]
    for bi in range(22):
        if bi in cab5_idx:
            continue
        tasks.append(("Cab5_plus1_E57", "P3", 6, f"e57_b{bi}", cab5_v + [e57_bases_v[bi]],
                      14.0, True, False, 8, 8500, 200 + bi))
    meta["P3"]["Cab5_plus1_E57"] = {"exhaustive": True, "count": 17, "m": 6, "target_T": 7}

    # 3c. EXHAUSTIVE Cabello5 + 1 extra Fourier diag(1, z_q^a, z_q^b) F across q in {3,4,5,6,8,9,10,12,18}!
    # Deduplicate mathematically identical bases across all q so every distinct basis is tested ONCE!
    cab5_f = [I3_MAT, diag_F(0, 0, 6), diag_F(0, 3, 6), diag_F(3, 0, 6), diag_F(3, 3, 6)]
    seen_bkeys = {basis_canon_key(B) for B in cab5_f}
    c5_f_cnt = 0
    for q in (6, 12, 18, 3, 4, 5, 8, 9, 10):
        q_new = 0
        for a in range(q):
            for b in range(q):
                Bn = diag_F(a, b, q)
                bk = basis_canon_key(Bn)
                if bk in seen_bkeys:
                    continue
                seen_bkeys.add(bk)
                q_new += 1; c5_f_cnt += 1
                is_hi = (q in (6, 12) and (a in (0, q//2) or b in (0, q//2)))
                tasks.append(("Cab5_plus1_Fourier", "P3", 6, f"q{q}_a{a}_b{b}", cab5_f + [Bn],
                              (8.0 if is_hi else 2.5), is_hi, False, (4 if q == 6 and q_new <= 6 else 0),
                              8500, 300 + c5_f_cnt))
        meta["P3"][f"Cab5_plus1_Fourier_q{q}_new"] = q_new
    meta["P3"]["Cab5_plus1_Fourier_total_distinct"] = c5_f_cnt
    print(f"  [Cab5+1_Fourier] {c5_f_cnt} distinct extra diag(1,z^a,z^b)F bases across q in {{3,4,5,6,8,9,10,12,18}}", flush=True)

    # 3d. Single-axis F7-type family {I_3, diag(1, 1, z_q^{b_k}) F} (ALWAYS has 3 inc-m lines + trine+e_2 POVM!)
    # Fix b_0 = 0 by diagonal phase symmetry; reduce by inversion b -> -b mod q!
    sa_cnt = 0
    for q in (4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 24):
        for m in (5, 6, 7):
            k_f = m - 1
            if q < k_f:
                continue
            # Generate distinct canonical subsets containing 0 (modulo shift + negation)
            tot_q = math.comb(q - 1, k_f - 1)
            cands = []
            seen_orb = set()
            if tot_q <= 500:
                it_c = itertools.combinations(range(1, q), k_f - 1)
            else:
                # Arithmetic progressions + symmetric + random
                raw_c = []
                for step in range(1, q):
                    pts = tuple(sorted((j * step) % q for j in range(k_f)))
                    if len(set(pts)) == k_f and pts[0] == 0:
                        raw_c.append(pts[1:])
                while len(raw_c) < 28:
                    raw_c.append(tuple(sorted(rng.sample(range(1, q), k_f - 1))))
                it_c = raw_c
            for rest in it_c:
                s = (0,) + rest
                orb = []
                for sh in s:
                    t1 = tuple(sorted((x - sh) % q for x in s))
                    t2 = tuple(sorted((sh - x) % q for x in s))
                    orb.append(t1); orb.append(t2)
                rep = min(orb)
                if rep not in seen_orb:
                    seen_orb.add(rep); cands.append(rep)
            # Keep all for small q<=10, else cap at 20 prioritizing evenly spaced / arithmetic
            if len(cands) > 20:
                cands = cands[:20]
            for rep in cands:
                sa_cnt += 1
                sv = [I3_MAT] + [diag_F(0, b, q) for b in rep]
                is_flag = (q in (6, 8, 10, 12) and m == 7 and rep == tuple(range(k_f)))
                tasks.append((f"F_single_axis_q{q}", "P3", m, f"q{q}_b{list(rep)}", sv,
                              (12.0 if is_flag else 3.5), is_flag, False, (6 if is_flag else 0),
                              8500, 1000 + sa_cnt))
    meta["P3"]["single_axis_F_total"] = sa_cnt
    print(f"  [F_single_axis] {sa_cnt} canonical orbits across q=4..24, m=5,6,7", flush=True)

    # 3e. General multi-phase Fourier {I_3, diag(1, z_q^{a_k}, z_q^{b_k}) F} across q in {3,4,5,6,7,8,9,10,12,14,15,18}
    mp_cnt = 0
    for q in (3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18):
        for m, n_keep in ((5, 10), (6, 10), (7, 8)):
            k_f = m - 1
            if q * q < k_f:
                continue
            pool_c = []
            seen_p = set()
            # Arithmetic progressions (k*da, k*db) + 2-axis crosses (a,0)/(0,b) + random
            for da in range(q):
                for db in range(q):
                    if da == 0 and db == 0: continue
                    pts = tuple(sorted(((j*da) % q, (j*db) % q) for j in range(k_f)))
                    if len(set(pts)) == k_f and pts not in seen_p:
                        seen_p.add(pts); pool_c.append(pts)
            # Axis-aligned union of (a, 0) and (0, b) (maximizes coplanarities!)
            ax_pts = [(a, 0) for a in range(q)] + [(0, b) for b in range(1, q)]
            if len(ax_pts) >= k_f:
                for _ in range(12):
                    pts = tuple(sorted(rng.sample(ax_pts, k_f)))
                    if pts not in seen_p:
                        seen_p.add(pts); pool_c.append(pts)
            while len(pool_c) < min(40, n_keep * 3):
                pts = {(0, 0)}
                while len(pts) < k_f:
                    pts.add((rng.randrange(q), rng.randrange(q)))
                t = tuple(sorted(pts))
                if t not in seen_p:
                    seen_p.add(t); pool_c.append(t)
            # Pick half deterministic high-structure (progressions/axes) + half random
            rng.shuffle(pool_c)
            chosen = pool_c[:n_keep]
            for pts in chosen:
                mp_cnt += 1
                sv = [I3_MAT] + [diag_F(a, b, q) for a, b in pts]
                tasks.append((f"Fourier_multi_q{q}", "P3", m, f"q{q}_{pts}", sv,
                              3.0, False, False, 0, 8500, 5000 + mp_cnt))
    meta["P3"]["multi_phase_F_total"] = mp_cnt

    # 3f. High-incidence mubF6 (q=6) seeds from `attack/povm/families/data/m7_batch_mubF6_s6_*.jsonl` (incl. 000..005, 000..004|011, 000..003|010|014, etc.)
    mub6_p = ROOT / "attack" / "povm" / "families" / "data"
    mub6_added = 0
    seen_m6 = set()
    for fn in ("m7_batch_mubF6_s6_0.jsonl", "m7_batch_mubF6_s6_1.jsonl"):
        fp = mub6_p / fn
        if not fp.exists():
            continue
        for line in fp.read_text().splitlines():
            if not line.strip(): continue
            r = json.loads(line)
            nm = r.get("name", "")
            if ":" not in nm or nm in seen_m6: continue
            seen_m6.add(nm)
            toks = nm.split(":")[1].split("|")
            if len(toks) == 6 and all(len(t) == 3 for t in toks):
                pts = [(int(t[1]), int(t[2])) for t in toks]
                sv = [I3_MAT] + [diag_F(a, b, 6) for a, b in pts]
                mub6_added += 1
                tasks.append(("mubF6_s6_attack", "P3", 7, nm, sv,
                              8.0, (r.get("lp_restricted", 99) <= 9.5), False,
                              (4 if r.get("lp_restricted", 99) <= 9.5 else 0), 8500, 9000 + mub6_added))
    meta["P3"]["mubF6_s6_attack_count"] = mub6_added
    print(f"  [P3 total] {len(tasks)} Fourier tasks (multi={mp_cnt}, mubF6_attack={mub6_added})", flush=True)

    # ==================== PRIORITY #4: CYCLOTOMIC & ROOT-SYSTEM LIBRARIES ====================
    print("=== Building Priority #4 (Cyclotomic & root-system libraries) ===", flush=True)
    s3 = math.sqrt(3.0)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    z8 = np.exp(1j * np.pi / 4.0)
    z12 = np.exp(1j * np.pi / 6.0)

    def build_z_ring(z, cap=360):
        alph = sorted({complex(round((a + b * z).real, 9), round((a + b * z).imag, 9))
                       for a in (-1, 0, 1) for b in (-1, 0, 1)}, key=lambda c: (c.real, c.imag))
        raw = [v for v in itertools.product(alph, repeat=3)
               if v != (0, 0, 0) and (0 in v or sum(abs(x)**2 for x in v) <= 4.5)]
        V = HAG.dedup_rays(raw)[:cap]
        bs, _, _, _ = HAG.bases_from_rays(V)
        return V, bs

    ph_alph = [0.0, 1.0, -1.0, 1j, -1j, phi, -phi, 1j*phi, -1j*phi, phi-1.0, -(phi-1.0)]
    raw_phi_i = [v for v in itertools.product(ph_alph, repeat=3)
                 if v != (0, 0, 0) and (0.0 in v or sum(abs(x)**2 for x in v) <= 5.5)]
    V_phi_i = HAG.dedup_rays(raw_phi_i)
    b_phi_i, _, _, _ = HAG.bases_from_rays(V_phi_i)

    # Plastic-constant (11, 18) 1-step closure from Round 6
    w_r6 = json.loads((ROOT / "round6" / "proj13" / "results" / "exact_onb_witnesses_r6.json").read_text())
    w11 = next(w for w in w_r6 if w["tag"] == "onb_k11_R18")
    qr = w11["root_approx"]
    V_pl = HAG.dedup_rays(np.array([[sum(c*(qr**pw) for pw, c in enumerate(poly)) for poly in row]
                                    for row in w11["vecs_poly"]], dtype=complex))
    raw_pl = list(V_pl) + [np.cross(V_pl[i], V_pl[j]) for i in range(len(V_pl)) for j in range(i+1, len(V_pl))
                           if np.linalg.norm(np.cross(V_pl[i], V_pl[j])) > 1e-8]
    V_plc = HAG.dedup_rays(raw_pl)
    b_plc, _, _, _ = HAG.bases_from_rays(V_plc)

    p4_specs = [
        ("sqrt3_real", lambda: HAG.build_alphabet_library([0, 1, -1, s3, -s3, 2, -2])[:2]),
        ("u8", lambda: HAG.build_roots_library(8)[:2]),
        ("u10", lambda: HAG.build_roots_library(10)[:2]),
        ("u12", lambda: HAG.build_roots_library(12)[:2]),
        ("u15", lambda: HAG.build_roots_library(15)[:2]),
        ("u18", lambda: HAG.build_roots_library(18)[:2]),
        ("Z_zeta8", lambda: build_z_ring(z8, cap=360)),
        ("Z_zeta12", lambda: build_z_ring(z12, cap=360)),
        ("Z_phi_i", lambda: (V_phi_i, b_phi_i)),
        ("gauss2", lambda: HAG.build_alphabet_library([0, 1, -1, 1j, -1j, 1+1j, 1-1j, -1+1j, -1-1j])[:2]),
        ("Plastic_k11_clos", lambda: (V_plc, b_plc)),
    ]
    p4_cnt = 0
    for nm, bfn in p4_specs:
        V, bs = bfn()
        nb = len(bs)
        # Precompute pairwise zero count for degree-biased sampling
        ov = np.abs(V @ V.conj().T) < 1e-8
        pz = np.zeros((nb, nb), dtype=int)
        for i in range(nb):
            for j in range(i+1, nb):
                c = sum(1 for a in bs[i] for b in bs[j] if ov[a, b])
                pz[i, j] = pz[j, i] = c
        bdeg = np.sum(pz > 0, axis=1)
        wt_p = (bdeg + 1.0) / np.sum(bdeg + 1.0)
        rng_np = np.random.default_rng(700 + p4_cnt)
        meta["P4"][nm] = {"rays": len(V), "bases": nb}
        print(f"  [P4 {nm:16s}] {len(V):3d}v / {nb:3d}b", flush=True)
        for m, n_pick in ((5, 18), (6, 18), (7, 14)):
            if nb < m: continue
            cands = []; cseen = set()
            # Generate 90 candidate tuples (mix high-degree, 0-zero MUB-like, and random), rank by inc>=3!
            n_pool = min(math.comb(nb, m), 80)
            if math.comb(nb, m) <= n_pool:
                cands = list(itertools.combinations(range(nb), m))
            else:
                for _ in range(n_pool * 4):
                    if len(cands) >= n_pool // 2: break
                    t = tuple(sorted(rng_np.choice(nb, size=m, replace=False, p=wt_p).tolist()))
                    if t not in cseen: cseen.add(t); cands.append(t)
                for _ in range(n_pool * 4):
                    if len(cands) >= n_pool: break
                    t = tuple(sorted(rng.sample(range(nb), m)))
                    if t not in cseen: cseen.add(t); cands.append(t)
            # Rank half by special-line incidence density (inc>=3, inc>=4) + keep half random!
            sc = [(_fast_inc_score([V[list(bs[bi])] for bi in t]), t) for t in cands]
            sc.sort(key=lambda x: (-x[0][0], -x[0][1], -x[0][2], -x[0][3]))
            chosen = [t for _, t in sc[:n_pick * 2 // 3]]
            ch_set = set(chosen)
            rem = [t for _, t in sc if t not in ch_set]
            chosen += rng.sample(rem, min(len(rem), n_pick - len(chosen)))
            for ri, t in enumerate(chosen):
                p4_cnt += 1
                sv = [V[list(bs[bi])] for bi in t]
                tasks.append((nm, "P4", m, f"t{list(t)}", sv,
                              (7.0 if ri == 0 else 2.5), (ri == 0), False, (4 if ri == 0 else 0),
                              8500, 12000 + p4_cnt))

    # ==================== PRIORITY #5: HYBRID NON-PROJECTIVE ALICE POVMs ====================
    print("=== Building Priority #5 (Hybrid non-projective Alice POVMs at m=5,6,7) ===", flush=True)
    p5_cnt = 0
    # 5a. real2 bases + {P9, P10} (8-outcome POVMs from followup/real-analogue-game.json!)
    rg = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text())
    r511_a = [np.array([o["vector"] for o in s], dtype=complex) for s in rg["alice"]]
    r511_b = [np.array([o["vector"] for o in s], dtype=complex) for s in rg["bob"]]
    P9, P10 = r511_b[9], r511_b[10]
    r511_b_onb = r511_b[:9]
    # Subsets of Real 5x11's 11 Bob settings including P9 and/or P10 at m=5,6,7
    for m, n_sub in ((5, 25), (6, 25), (7, 20)):
        # With P9 only
        for c in rng.sample(list(itertools.combinations(range(9), m - 1)), min(math.comb(9, m-1), n_sub // 2)):
            p5_cnt += 1
            tasks.append(("real5x11_bob_plus_P9", "P5", m, f"b{list(c)}+P9",
                          [r511_b_onb[i] for i in c] + [P9], 4.0, (p5_cnt <= 3), False, 0, 10000, 20000 + p5_cnt))
        # With P9 + P10
        for c in rng.sample(list(itertools.combinations(range(9), m - 2)), min(math.comb(9, m-2), n_sub // 2)):
            p5_cnt += 1
            tasks.append(("real5x11_bob_plus_P9P10", "P5", m, f"b{list(c)}+P9+P10",
                          [r511_b_onb[i] for i in c] + [P9, P10], 4.5, (p5_cnt % 10 == 0), False, 0, 12000, 20000 + p5_cnt))
    # Real 5x11's 5 Alice bases + P9 / P10 (m=6, m=7) AND 4 of Alice + P9, 3 of Alice + P9+P10 (m=5)
    for drop_a in range(5):
        p5_cnt += 1
        tasks.append(("real5x11_alice_hyb", "P5", 5, f"a_drop{drop_a}+P9",
                      [r511_a[i] for i in range(5) if i != drop_a] + [P9], 8.0, True, False, 4, 10000, 21000 + p5_cnt))
        p5_cnt += 1
        tasks.append(("real5x11_alice_hyb", "P5", 6, f"a_drop{drop_a}+P9+P10",
                      [r511_a[i] for i in range(5) if i != drop_a] + [P9, P10], 8.0, True, False, 4, 12000, 21000 + p5_cnt))
    for lbl, sv, mm in [
        ("alice5+P9", r511_a + [P9], 6),
        ("alice5+P10", r511_a + [P10], 6),
        ("alice5+P9+P10", r511_a + [P9, P10], 7),
    ]:
        p5_cnt += 1
        tasks.append(("real5x11_alice_hyb", "P5", mm, lbl, sv, 12.0, True, False, 6, 16000, 21500 + p5_cnt))
    # Random real2 (49v/26b) bases + P9 / P10 at m=5, 6, 7
    V_r2, b_r2, _, _, _ = HAG.build_alphabet_library([0, 1, -1, 2, -2])
    for m in (5, 6, 7):
        for ri in range(12):
            c1 = tuple(sorted(rng.sample(range(26), m - 1)))
            p5_cnt += 1
            tasks.append(("real2_plus_P9P10", "P5", m, f"r2_{list(c1)}+P9",
                          [V_r2[list(b_r2[i])] for i in c1] + [P9], 3.5, False, False, 0, 10000, 22000 + p5_cnt))
            c2 = tuple(sorted(rng.sample(range(26), m - 2)))
            p5_cnt += 1
            tasks.append(("real2_plus_P9P10", "P5", m, f"r2_{list(c2)}+P9P10",
                          [V_r2[list(b_r2[i])] for i in c2] + [P9, P10], 4.0, False, False, 0, 10000, 22000 + p5_cnt))

    # 5b. E57 bases + Titov-12 4-outcome POVMs at m = 5, 6 (exhaustive key families!)
    hl_set = {tp[0] for tp in G57.titov_povms}
    mub4_idx = [bi for bi, bas in enumerate(G57.bases) if set(bas) <= hl_set]
    mub4_v = [e57_bases_v[i] for i in mub4_idx]
    # 4MUB + 1T (all 12 -> 12 tasks), 4MUB + 2T (20 distinct pairs)
    for ti in range(12):
        p5_cnt += 1
        tasks.append(("E57_4MUB_plus_1T", "P5", 5, f"4MUB+T{ti}", mub4_v + [titov_v[ti]],
                      10.0, (ti < 3), False, (4 if ti == 0 else 0), 8500, 23000 + p5_cnt))
    for t1, t2 in rng.sample(list(itertools.combinations(range(12), 2)), 20):
        p5_cnt += 1
        tasks.append(("E57_4MUB_plus_2T", "P5", 6, f"4MUB+T{t1}_T{t2}", mub4_v + [titov_v[t1], titov_v[t2]],
                      6.0, (p5_cnt % 7 == 0), False, 0, 8500, 23200 + p5_cnt))
    # Cab5 + 1T (EXHAUSTIVE all 12!)
    for ti in range(12):
        p5_cnt += 1
        tasks.append(("E57_Cab5_plus_1T", "P5", 6, f"Cab5+T{ti}", cab5_v + [titov_v[ti]],
                      12.0, True, False, (6 if ti < 3 else 0), 8500, 23500 + p5_cnt))
    # 4 of Cab5 + 1T (m=5) and + 2T (m=6)
    for di in range(5):
        c4 = [cab5_v[k] for k in range(5) if k != di]
        for ti in (0, 3, 6, 9):
            p5_cnt += 1
            tasks.append(("E57_4ofCab5_plus_1T", "P5", 5, f"c4d{di}+T{ti}", c4 + [titov_v[ti]],
                          5.0, False, False, 0, 8500, 23700 + p5_cnt))
        for t1, t2 in ((0, 1), (0, 3), (0, 6), (6, 9)):
            p5_cnt += 1
            tasks.append(("E57_4ofCab5_plus_2T", "P5", 6, f"c4d{di}+T{t1}_{t2}", c4 + [titov_v[t1], titov_v[t2]],
                          5.0, False, False, 0, 8500, 23900 + p5_cnt))
    # Pure Titov 5T (m=5), 6T (m=6), 7T (m=7) + mixed 3E+2T, 3E+3T, 2E+4T, 1E+5T
    for m, n_s in ((5, 16), (6, 16), (7, 12)):
        for _ in range(n_s):
            ts = tuple(sorted(rng.sample(range(12), m)))
            p5_cnt += 1
            tasks.append(("Pure_Titov_POVM", "P5", m, f"T{list(ts)}", [titov_v[t] for t in ts],
                          4.0, False, False, 0, 12000, 24100 + p5_cnt))
    for ne, nt in ((3, 2), (2, 3), (3, 3), (2, 4), (1, 5)):
        for _ in range(12):
            es = tuple(sorted(rng.sample(range(22), ne)))
            ts = tuple(sorted(rng.sample(range(12), nt)))
            p5_cnt += 1
            tasks.append((f"E57_{ne}E_{nt}T", "P5", ne + nt, f"E{list(es)}+T{list(ts)}",
                          [e57_bases_v[e] for e in es] + [titov_v[t] for t in ts],
                          3.5, False, False, 0, 10000, 24500 + p5_cnt))

    # 5c. F7 subsets + 4-outcome trine+e_2 POVM at m=5, 6, 7!
    trine_v = np.array([
        [1.0, -1.0, 0.0], [1.0, -W3**2, 0.0], [1.0, -W3, 0.0], [0.0, 0.0, 1.0],
    ], dtype=complex)
    for drop_i in range(7):
        sub = [f7_bases[k] for k in range(7) if k != drop_i]
        p5_cnt += 1
        tasks.append(("F7_drop1_plus_trine", "P5", 7, f"drop{drop_i}+trine", sub + [trine_v],
                      10.0, True, False, (4 if drop_i in (0, 1) else 0), 8500, 25000 + p5_cnt))
    for pair in itertools.combinations(range(7), 2):
        sub = [f7_bases[k] for k in range(7) if k not in pair]
        p5_cnt += 1
        tasks.append(("F7_drop2_plus_trine", "P5", 6, f"drop{pair[0]}_{pair[1]}+trine", sub + [trine_v],
                      6.0, (pair == (0, 1)), False, 0, 8500, 25100 + p5_cnt))
    for tri in rng.sample(list(itertools.combinations(range(7), 3)), 10):
        sub = [f7_bases[k] for k in range(7) if k not in tri]
        p5_cnt += 1
        tasks.append(("F7_drop3_plus_trine", "P5", 5, f"drop{list(tri)}+trine", sub + [trine_v],
                      5.0, False, False, 0, 8500, 25200 + p5_cnt))

    # 5d. Peres-33 bases + exact in-library rank-1 4-outcome real POVM splits!
    s2 = math.sqrt(2.0)
    p33_raw = []
    for p in set(itertools.permutations([1, 0, 0])): p33_raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])): p33_raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * s2])): p33_raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * s2])): p33_raw.append(p)
    V_p33 = HAG.dedup_rays(p33_raw)
    b_p33, _, _, _ = HAG.bases_from_rays(V_p33)
    p33_4o = find_inlib_4outcome_povms(V_p33, max_out=36)
    meta["P5"]["Peres33_exact_4outcome_povms_found"] = len(p33_4o)
    print(f"  [Peres-33 4-outcome POVMs] discovered {len(p33_4o)} exact in-library rank-1 4-outcome POVMs!", flush=True)
    if p33_4o:
        for m in (5, 6, 7):
            for n4 in (1, 2):
                for _ in range(14):
                    bs_pick = tuple(sorted(rng.sample(range(len(b_p33)), m - n4)))
                    p4_pick = tuple(sorted(rng.sample(range(len(p33_4o)), n4)))
                    sv = [V_p33[list(b_p33[i])] for i in bs_pick] + [V_p33[list(p33_4o[j][0])] for j in p4_pick]
                    p5_cnt += 1
                    tasks.append(("Peres33_plus_4o", "P5", m, f"b{list(bs_pick)}+p4_{list(p4_pick)}",
                                  sv, 3.5, False, False, 0, 10000, 26000 + p5_cnt))
    # Also Peres-33 bases + sqrt(3) planar trine+u splits (1 or 2 bases split into exact trine+u!)
    for m in (5, 6, 7):
        for _ in range(10):
            bs_pick = tuple(sorted(rng.sample(range(len(b_p33)), m)))
            sv = []
            for k, bi in enumerate(bs_pick):
                B = np.real(V_p33[list(b_p33[bi])])
                if k == 0:
                    u, v, w = B[0], B[1], B[2]
                    sv.append(np.array([u, v, -0.5*v + 0.5*s3*w, -0.5*v - 0.5*s3*w], dtype=complex))
                else:
                    sv.append(B.astype(complex))
            p5_cnt += 1
            tasks.append(("Peres33_trine_split", "P5", m, f"b{list(bs_pick)}_tr0",
                          sv, 3.5, False, False, 0, 10000, 27000 + p5_cnt))

    jl_path = R8 / "results" / "hunt_p345_r8.jsonl"
    results = []
    done_keys = set()
    if args.resume and jl_path.exists():
        for ln in jl_path.read_text(encoding="utf-8").splitlines():
            ln = ln.strip()
            if not ln: continue
            try:
                rr = json.loads(ln)
            except json.JSONDecodeError:
                continue
            dk = (rr["family"], rr["m"], rr["label"])
            if dk not in done_keys:
                done_keys.add(dk); results.append(rr)
    rem_tasks = [t for t in tasks if (t[0], t[2], t[3]) not in done_keys]
    meta["P5"]["total_hybrid_tasks"] = p5_cnt
    print(f"=== Dispatching {len(rem_tasks)} rem (resumed={len(results)}/{len(tasks)}) P3/P4/P5 tasks on {args.procs} cores ===", flush=True)

    alarms = [r for r in results if r["alarm"]]
    t_run = time.time()
    with open(jl_path, "w", encoding="utf-8") as jf:
        for rr in results:
            jf.write(json.dumps(rr) + "\n")
        jf.flush()
        with Pool(args.procs) as pool:
            for idx, r in enumerate(pool.imap_unordered(_eval_vec_task, rem_tasks, chunksize=3), 1):
                results.append(r)
                jf.write(json.dumps(r) + "\n")
                if r["alarm"]:
                    alarms.append(r)
                    print(f"  !!! ALARM !!! [{r['priority']}] {r['family']} m={r['m']} {r['label']} "
                          f"at_I={r['at_I']} nm_min={r['nonmax_min_lb']}", flush=True)
                if idx % 150 == 0 or idx == len(rem_tasks):
                    jf.flush()
                    print(f"  [P3/P4/P5 progress] {len(results)}/{len(tasks)} done (+{idx}/{len(rem_tasks)} in {time.time()-t_run:.1f}s), "
                          f"alarms={len(alarms)}", flush=True)

    by_fm = {}
    for r in results:
        by_fm.setdefault((r["priority"], r["family"], r["m"]), []).append(r)

    summary_rows = []
    tightest = []
    for (prio, fam, m), rows in sorted(by_fm.items()):
        w_cnt = Counter(r["w_status"] for r in rows)
        m_cnt = Counter(r["at_I"]["method"] for r in rows)
        lbs = [r["at_I"]["best_lb"] for r in rows if r["at_I"]["best_lb"] is not None]
        nm_tot = sum(r["nonmax_probed"] for r in rows)
        nm_excl = sum(sum(1 for x in r["nonmax_details"] if x["excluded"]) for r in rows)
        summary_rows.append({
            "priority": prio, "family": fam, "m": m, "target_T": TARGET_T[m],
            "tested": len(rows),
            "comp_true_count": sum(1 for r in rows if r["comp"]),
            "comp_false_count": sum(1 for r in rows if not r["comp"]),
            "w_status_counts": dict(sorted(w_cnt.items())),
            "at_I_method_counts": dict(sorted(m_cnt.items())),
            "min_best_lb_at_I": (round(min(lbs), 6) if lbs else None),
            "max_inc_seen": max(r["max_inc"] for r in rows),
            "max_n_inc_ge3": max(r["n_inc_ge3"] for r in rows),
            "nonmax_states_probed": nm_tot, "nonmax_states_excluded": nm_excl,
            "alarms": sum(1 for r in rows if r["alarm"]),
        })
        live = [r for r in rows if r["at_I"]["in_W"] and r["at_I"]["best_lb"] is not None]
        if live:
            br = min(live, key=lambda x: (x["at_I"]["best_lb"] - x["target_T"], -x["n_inc_ge3"]))
            tightest.append({
                "priority": prio, "family": fam, "m": m, "target_T": TARGET_T[m],
                "label": br["label"], "outcome_profile": br["outcome_profile"],
                "nw": br["nw"], "comp": br["comp"], "nr": br["nr"], "nl": br["nl"],
                "max_inc": br["max_inc"], "n_inc_ge3": br["n_inc_ge3"],
                "best_lb": br["at_I"]["best_lb"], "lp_restricted": br["at_I"]["lp_restricted"],
                "method": br["at_I"]["method"], "margin": round(br["at_I"]["best_lb"] - TARGET_T[m], 6),
                "kpart_refuted": br["at_I"]["kpart_refuted"],
                "nonmax_probed": br["nonmax_probed"], "nonmax_min_lb": br["nonmax_min_lb"],
            })

    tightest.sort(key=lambda x: (x["margin"], -x["n_inc_ge3"]))
    out = {
        "total_tasks": len(results),
        "by_priority_counts": dict(sorted(Counter(r["priority"] for r in results).items())),
        "total_comp_true": sum(1 for r in results if r["comp"]),
        "total_comp_false": sum(1 for r in results if not r["comp"]),
        "total_nonmax_states_probed": sum(r["nonmax_probed"] for r in results),
        "total_alarms": len(alarms),
        "alarms": alarms,
        "meta": meta,
        "f7_drop1_all": sorted([r for r in results if r["family"] == "F7_drop1"], key=lambda x: x["label"]),
        "cab5_plus1_e57_all": sorted([r for r in results if r["family"] == "Cab5_plus1_E57"], key=lambda x: x["label"]),
        "cab5_plus1_titov_all": sorted([r for r in results if r["family"] == "E57_Cab5_plus_1T"], key=lambda x: x["label"]),
        "summary_by_family_m": summary_rows,
        "tightest_by_family_m": tightest,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    op = R8 / "results" / "hunt_p345_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"DONE P3/P4/P5 in {out['elapsed_sec']}s: tasks={len(results)} comp={out['total_comp_true']}/{len(results)} "
          f"nonmax={out['total_nonmax_states_probed']} alarms={len(alarms)}", flush=True)
    print("  Top 12 tightest (margin = best_lb - T(m)):")
    for x in tightest[:12]:
        print(f"    [{x['priority']}] {x['family']:24s} m={x['m']} T={x['target_T']} lb={x['best_lb']} "
              f"(+{x['margin']}) lp_r={x['lp_restricted']} meth={x['method']} {x['label']}", flush=True)


if __name__ == "__main__":
    main()
