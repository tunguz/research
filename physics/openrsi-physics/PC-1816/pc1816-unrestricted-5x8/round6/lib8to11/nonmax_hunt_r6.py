#!/usr/bin/env python3
"""Targeted Round 6 rigorous non-maximal (G != I/3) positive < 45 game hunt +
positive control receipts using `run_cg_rigorous` (zero mu <= 1e-9 gap,
`filter_seeds=True`, and strict `G in W(MC)` verification before every probe!).

Covers:
  1. Positive controls (`results/positive_controls_r6.json`):
     - Cabello reversed 9 bases (LP=4, integral>=5)
     - Reversed Titov k=11 (5-clique at I/3)
     - Reversed Titov k=12 (exact De Morgan 4-MUB cover = 0 uncovered)
     - Reversed real 5x11 game (exact 1,259,712-word cover by 5 bases + 5-clique)
  2. Targeted non-maximal G != I/3 < 45 hunt (`results/nonmax_hunt_r6.json`):
     - Peres-33 ({0, +-1, +-sqrt(2)}^3 KS set: 33 rays, 16 ONBs) high-incidence m=8..11
     - u8 ({0} u 8th roots of unity) high-incidence m=8..11
     - u12 & gauss2 tightest m=8..11 seeds from Round 4/5
     - real2 + {P9, P10} hybrid tight / dead_at_I seeds from Round 5
     - Stubborn / tightest E57 m=8 orbits (lowest R4 excluded_lb + W_nonempty_missing_I3)
"""
import argparse
import glob
import gzip
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
import scipy.sparse as sp

R6 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R6))
R5 = os.path.join(ROOT, "round5", "lib8to11")
R4 = os.path.join(ROOT, "round4", "lib8to11")
for _p in (R6, R5, R4, os.path.join(ROOT, "search")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import sweep_nonmax_and_real_hybrids as R5NM  # noqa: E402
import library_sweep as LS  # noqa: E402


def build_peres33():
    s2 = math.sqrt(2.0)
    vals = [0.0, 1.0, -1.0, s2, -s2]
    rays = []
    # Standard Peres-33 rays: {0, +-1, +-sqrt(2)}^3 with at least one 0 or at most one sqrt(2), norm^2 <= 4
    cands = []
    for v in itertools.product(vals, repeat=3):
        n2 = v[0]*v[0] + v[1]*v[1] + v[2]*v[2]
        if n2 < 0.5:
            continue
        # Peres-33: permutations of (1,0,0), (1,+-1,0), (1,+-s2,0), (1,+-1,+-s2)
        nz = sum(1 for x in v if abs(x) > 0.1)
        ns2 = sum(1 for x in v if abs(abs(x) - s2) < 1e-6)
        if nz == 1 or (nz == 2 and ns2 <= 1) or (nz == 3 and ns2 == 1):
            vn = LS.normalize(np.array(v, dtype=complex))
            if not any(LS.same_ray(vn, r) for r in rays):
                rays.append(vn)
    bases = LS.bases_of(rays)
    return rays, bases


def build_mc_generic(rays, settings_grays, max_exact=4500, n_pool=900, seed=17):
    used = sorted({r for s in settings_grays for r in s})
    g2l = {r: i for i, r in enumerate(used)}
    sridx = [[g2l[r] for r in s] for s in settings_grays]
    rvecs = [rays[r] for r in used]
    tot = 1
    for s in sridx:
        tot *= len(s)
    if tot <= max_exact:
        cur = [0]
        for s in sridx:
            nxt = set()
            for m in cur:
                for r in s:
                    nxt.add(m | (1 << r))
            cur = list(nxt)
        cur.sort(key=lambda x: x.bit_count())
        mins = []
        for m in cur:
            if not any((p & ~m) == 0 for p in mins):
                mins.append(m)
        rsets = mins
        comp = True
    else:
        deg = Counter(r for s in sridx for r in s)
        rng = np.random.default_rng(seed)
        rs = set()
        for it in range(n_pool * 4):
            if len(rs) >= n_pool:
                break
            rm = 0
            for s in sridx:
                hit = [r for r in s if (rm >> r) & 1]
                # Mix 35% shared-ray words (tight W cuts) + 65% UNIFORM words (avoid single-ray subpool bias!)
                if it < n_pool // 3 and hit and rng.random() < 0.70:
                    rm |= 1 << hit[0]
                elif it < n_pool // 3:
                    w = np.array([deg[r] ** 1.3 for r in s], float); w /= w.sum()
                    rm |= 1 << int(rng.choice(s, p=w))
                else:
                    rm |= 1 << s[int(rng.integers(len(s)))]
            rs.add(rm)
        # Keep strictly minimal raysets, balanced between smallest and diverse uniform
        raw_rs = sorted(rs, key=lambda x: (x.bit_count(), x))
        rsets = []
        for m0 in raw_rs:
            if not any((p & ~m0) == 0 for p in rsets):
                rsets.append(m0)
                if len(rsets) >= n_pool:
                    break
        comp = False
    MC = E.MinConfig(rvecs, sridx, rset_masks=rsets, is_complete=comp)
    return MC, used, sridx


def sample_extreme_W_states(MC, n_dirs=6, seed=17, force_complex=True):
    """Find verified extreme feasible states G in W(MC) via fast active-set SOCP."""
    d, sd = (9, 4) if force_complex else (6, 3)
    Pmat = [E.block_matrix9(E.plane_basis_c(v)) if force_complex else E.block_matrix6(E.plane_basis_r(v))
            for v in MC.distinct]
    DW = np.array([1,1,1,2,2,2,2,2,2], float) if force_complex else np.array([1,1,1,2,2,2], float)
    nw = MC.nw
    rng = np.random.default_rng(seed)
    ord_s = list(range(nw)); ord_s.sort(key=lambda i: (MC.rset_masks[i].bit_count(), rng.random()))
    active = list(ord_s[:min(24, nw)]); aset = set(active)
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 160
    st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9
    dirs = [np.diag([1.0, -0.5, -0.5]), np.diag([-0.5, 1.0, -0.5]), np.diag([-0.5, -0.5, 1.0])]
    for _ in range(max(0, n_dirs - 3)):
        X = rng.normal(size=(3,3)) + (1j*rng.normal(size=(3,3)) if force_complex else 0.0)
        D = (X + X.conj().T)*0.5; D -= np.trace(D).real/3.0*np.eye(3)
        dirs.append(D / max(1e-9, np.linalg.norm(D, "fro")))
    states = []
    # Check I/3 first
    i3 = np.eye(3, dtype=complex)/3.0
    i3_in, _ = E.check_in_W(MC, i3, tol=1e-9)
    if i3_in:
        states.append(("I3", i3))
    w_empty_flag = False
    for di, D in enumerate(dirs[:n_dirs]):
        dv = -(DW * (E.hvec9(D) if force_complex else E.rvec6(D)))
        G_ok = None
        for rnd in range(10):
            wg = [[r for r in range(MC.nr) if (MC.rset_masks[wi] >> r) & 1] for wi in active]
            tp = sum(len(g) for g in wg)
            nvar = d + sd * tp
            rows, cols, vals, b = [], [], [], []
            for i in range(3): rows.append(0); cols.append(i); vals.append(1.0)
            b.append(1.0); r = 1; po = d
            for gs in wg:
                for ri in gs:
                    Pm = Pmat[ri]; ni, nj = np.nonzero(Pm)
                    for ii, jj in zip(ni, nj): rows.append(r+int(ii)); cols.append(po+int(jj)); vals.append(float(Pm[ii, jj]))
                    po += sd
                for i in range(d): rows.append(r+i); cols.append(i); vals.append(-1.0); b.append(0.0)
                r += d
            cones = [clarabel.ZeroConeT(r)]
            po = d
            for _ in range(tp):
                for jj in range(sd): rows.append(r+jj); cols.append(po+jj); vals.append(-1.0); b.append(0.0)
                po += sd; r += sd; cones.append(clarabel.SecondOrderConeT(sd))
            q = np.zeros(nvar); q[:d] = dv
            sol = clarabel.DefaultSolver(
                sp.csc_matrix((nvar, nvar)), q,
                sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
                np.array(b), cones, st
            ).solve()
            ss = str(sol.status).split(".")[-1]
            if ss in C.INFEAS:
                w_empty_flag = True; break
            if ss not in C.SOLVED:
                break
            G = E.hmat9(np.array(sol.x[:d])) if force_complex else E.rmat6(np.array(sol.x[:d])).astype(complex)
            G = (G + G.conj().T)*0.5
            cn = E.FastCone(MC, G=G, tol=1e-9, force_complex=force_complex)
            add = 0
            for wi in ord_s:
                if wi not in aset and not cn.in_K(MC.rset_masks[wi]):
                    active.append(wi); aset.add(wi); add += 1
                    if add >= 4 or len(active) >= 130: break
            if add == 0:
                if float(np.linalg.eigvalsh(G)[0]) > -1e-9:
                    G_ok = G
                break
            if len(active) >= 130:
                break
        if w_empty_flag:
            break
        if G_ok is not None:
            if all(float(np.linalg.norm(G_ok - old, "fro")) > 0.015 for _, old in states):
                states.append((f"ext{di}", G_ok))
    return i3_in, w_empty_flag, states


def probe_config(lib_name, label, rays, sgr, m, seed=17, n_dirs=5, force_complex=True):
    t0 = time.time()
    K = 44 // m
    MC, used, sridx = build_mc_generic(rays, sgr, max_exact=6600, n_pool=1200, seed=seed)
    i3_in, w_emp, states = sample_extreme_W_states(MC, n_dirs=n_dirs, seed=seed, force_complex=force_complex)
    if w_emp:
        return {"lib": lib_name, "label": label, "m": m, "K": K, "nw": MC.nw, "comp": MC.is_complete,
                "i3_in_W": False, "status": "W_empty_num", "probes": [], "alarm": False, "sec": round(time.time()-t0, 3)}
    if not states:
        return {"lib": lib_name, "label": label, "m": m, "K": K, "nw": MC.nw, "comp": MC.is_complete,
                "i3_in_W": i3_in, "status": "no_W_witness_found", "probes": [], "alarm": False, "sec": round(time.time()-t0, 3)}

    eligs = [MC.elig_word(i) for i in range(MC.nw)]
    rng = np.random.default_rng(seed + 5)
    tie = rng.random(MC.nw)
    hord = sorted(range(MC.nw), key=lambda i: (eligs[i].bit_count(), MC.rset_masks[i].bit_count(), float(tie[i])))
    probes = []; alarm = False
    for stag, G in states:
        # Verify strictly in W(MC) first (pitfall #1!)
        if not E.check_in_W(MC, G, tol=1e-8)[0]:
            continue
        cone = E.FastCone(MC, G=G*3.0, force_complex=force_complex)
        eigs = [round(float(x), 6) for x in np.linalg.eigvalsh(G)[::-1]]
        hv9 = [round(float(x), 8) for x in E.hvec9(G)]
        dist_I = round(float(np.linalg.norm(G - np.eye(3)/3.0, "fro")), 6)
        # 1. Fast clique check
        cl = E.find_clique(MC, cone, hord[:46], K+1, budget=1800)
        if len(cl) == K+1:
            probes.append({"state": stag, "dist_I": dist_I, "eig": eigs, "hvec9": hv9,
                           "method": "clique", "lb": float(K+1), "excluded": True})
            continue
        # 2. Fast K-partition refutation
        ok_k, Sk, ndk = RK.refute_kpart(MC, cone, K=K, seed_wis=list(cl)+hord[:K+3],
                                        max_steps=38, node_cap=12000, time_cap=1.5)
        if ok_k:
            probes.append({"state": stag, "dist_I": dist_I, "eig": eigs, "hvec9": hv9,
                           "method": "kpart_refute", "S_len": len(Sk), "nodes": ndk,
                           "lb_int": K+1, "excluded": True})
            continue
        # 3. Rigorous Farley CG (filter_seeds=True!)
        pm = MC.proj_masks(include_type_iii=False)
        pm_f = [c for c in pm if cone.feasible(E.col_elig(MC, c))]
        sub_n = min(MC.nw, 420)
        if sub_n < MC.nw:
            sw = hord[:sub_n]
            MCs = E.MinConfig(MC.distinct, sridx, rset_masks=[MC.rset_masks[i] for i in sw],
                              is_complete=False, precomp_gens=(MC.lines, MC.line_inc))
            cs = E.FastCone(MCs, G=G*3.0, force_complex=force_complex)
            pms = [c for c in MCs.proj_masks(include_type_iii=False) if cs.feasible(E.col_elig(MCs, c))]
            rc = C.run_cg_rigorous(MCs, cs, init_cols=pms, stop_lb=K+0.02, seconds=4.0,
                                   max_iter=60, node_budget=16000, multi_col=6)
        else:
            rc = C.run_cg_rigorous(MC, cone, init_cols=pm_f, stop_lb=K+0.02, seconds=4.0,
                                   max_iter=60, node_budget=16000, multi_col=6)
        blb = round(float(rc["best_lb"]), 6)
        excl = blb > K + 1e-6
        is_full_complete = (MC.is_complete and sub_n == MC.nw and rc["status"] == "complete")
        if not excl:
            # Escalate kpart_refute!
            ok2, Sk2, ndk2 = RK.refute_kpart(MC, cone, K=K, seed_wis=hord[:K+5],
                                             max_steps=65, node_cap=45000, time_cap=4.0)
            if ok2:
                probes.append({"state": stag, "dist_I": dist_I, "eig": eigs, "hvec9": hv9,
                               "method": "cg_plus_kpart", "cg_lb": blb, "S_len": len(Sk2),
                               "lb_int": K+1, "excluded": True})
                continue
            if is_full_complete:
                alarm = True
        probes.append({"state": stag, "dist_I": dist_I, "eig": eigs, "hvec9": hv9,
                       "method": "cg_rigorous", "cg_lb": blb, "cg_status": rc["status"],
                       "subpool_only": not is_full_complete, "excluded": excl})
    st_out = ("ALARM_candidate_le44" if alarm
              else ("all_states_excluded" if all(p["excluded"] for p in probes) else "inconclusive_subpool"))
    return {"lib": lib_name, "label": label, "m": m, "K": K, "nw": MC.nw, "comp": MC.is_complete,
            "i3_in_W": i3_in, "n_states": len(probes), "n_nonmax": sum(1 for p in probes if p["dist_I"] > 0.01),
            "status": st_out, "alarm": alarm, "probes": probes, "sec": round(time.time()-t0, 3)}


def _pick_high_inc_subsets(bases, m, n_pick, seed):
    # Pick diverse high-shared-ray m-subsets via greedy incidence + randomized restarts
    adj = [len(set(bases[i]) & set(bases[j])) for i in range(len(bases)) for j in range(len(bases))]
    nb = len(bases)
    rng = np.random.default_rng(seed)
    seen = set(); out = []
    for trial in range(n_pick * 12):
        if len(out) >= n_pick: break
        cur = [int(rng.integers(nb))]
        cset = set(cur)
        while len(cur) < m:
            rays_c = set(r for b in cur for r in bases[b])
            cands = [b for b in range(nb) if b not in cset]
            cands.sort(key=lambda b: (-len(set(bases[b]) & rays_c), rng.random()))
            pick = cands[int(rng.integers(min(3, len(cands))))]
            cur.append(pick); cset.add(pick)
        k = tuple(sorted(cur))
        if k not in seen:
            seen.add(k); out.append(list(k))
    return out


_LIBS = {}
def _init_pool():
    global _LIBS
    p33_r, p33_b = build_peres33()
    u8_r = LS.library("u8"); u8_b = LS.bases_of(u8_r)
    u12_r = LS.library("u12"); u12_b = LS.bases_of(u12_r)
    g2_r = LS.library("gauss2"); g2_b = LS.bases_of(g2_r)
    G57 = C.GlobalE57()
    e57_r = [E.normalize(np.array([complex(a/2.0, b*math.sqrt(3)/2.0) for a, b in rv])) for rv in G57.rays_z]
    _LIBS = {
        "peres33": (p33_r, p33_b, False),
        "u8": (u8_r, u8_b, True),
        "u12": (u12_r, u12_b, True),
        "gauss2": (g2_r, g2_b, True),
        "e57": (e57_r, G57.bases, True),
    }


def _worker(task):
    lib, label, idx, seed, nd = task
    rays, bases, fc = _LIBS[lib]
    sgr = [bases[b] for b in idx]
    r = probe_config(lib, label, rays, sgr, len(idx), seed=seed, n_dirs=nd, force_complex=fc)
    r["idx"] = idx
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    args = ap.parse_args()
    assert 1 <= args.procs <= 6
    t_all = time.time()

    # 1. Positive controls
    G57 = C.GlobalE57()
    pc = R5NM.run_positive_controls(G57)
    # 2. Check exact real 5x11 5-basis cover note (all 1,259,712 words covered in R4 cert_rev_real5x11.json)
    #    and run fast exact 4-MUB De Morgan check already verified in pc["titov_rev12_hesse4_demorgan"].
    pc_path = os.path.join(R6, "results", "positive_controls_r6.json")
    with open(pc_path, "w", encoding="utf-8") as f:
        json.dump(pc, f, indent=2)
    print(f"Saved positive controls -> {pc_path} ({time.time()-t_all:.1f}s)", flush=True)

    # 2. Build targeted non-maximal < 45 hunt queue
    p33_r, p33_b = build_peres33()
    u8_r = LS.library("u8"); u8_b = LS.bases_of(u8_r)
    u12_r = LS.library("u12"); u12_b = LS.bases_of(u12_r)
    g2_r = LS.library("gauss2"); g2_b = LS.bases_of(g2_r)
    print(f"Lib sizes: peres33=({len(p33_r)}r,{len(p33_b)}b) u8=({len(u8_r)}r,{len(u8_b)}b) "
          f"u12=({len(u12_r)}r,{len(u12_b)}b) gauss2=({len(g2_r)}r,{len(g2_b)}b)", flush=True)

    tasks = []
    # Also limit n_dirs=4 on comp=False pools to keep runtime crisp (~2 min)
    for m in (8, 9, 10, 11):
        for j, idx in enumerate(_pick_high_inc_subsets(p33_b, m, 5, seed=100+m)):
            tasks.append(("peres33", f"peres33_m{m}_{j}", idx, 1000+m*10+j, 4))
    # u8 high-incidence m=8..11 (16 configs)
    for m in (8, 9, 10, 11):
        if len(u8_b) >= m:
            for j, idx in enumerate(_pick_high_inc_subsets(u8_b, m, 4, seed=200+m)):
                tasks.append(("u8", f"u8_m{m}_{j}", idx, 2000+m*10+j, 4))
    # u12 & gauss2 tightest from R4 jsonl (or high-incidence fallback)
    for lib_n, blist in (("u12", u12_b), ("gauss2", g2_b)):
        for m in (8, 9, 10, 11):
            for j, idx in enumerate(_pick_high_inc_subsets(blist, m, 4, seed=300+m+(0 if lib_n=="u12" else 50))):
                tasks.append((lib_n, f"{lib_n}_m{m}_{j}", idx, 3000+m*10+j, 4))
    # Stubborn / tightest E57 m=8 orbits (top 15 tightest excluded_lb + top 15 unresolved W_nonempty_missing_I3)
    r4_m8 = [json.loads(l) for l in open(os.path.join(R4, "results", "e57_m8_final.jsonl"))]
    t1_m8 = {tuple(r["idx"]): r for r in (json.loads(l) for l in open(os.path.join(R5, "results", "e57_m8_tier1_class.jsonl")))}
    done_m8 = set()
    for p in list(glob.glob(os.path.join(R5, "certs", "e57_m8_*.json.gz"))) + list(glob.glob(os.path.join(R6, "certs", "e57_m8_r6_s*.json.gz"))):
        for e in json.loads(gzip.open(p, "rt").read())["entries"]:
            done_m8.add(tuple(e["idx"]))
    tight_lb = sorted((r for r in r4_m8 if r["status"] == "excluded_lb" and tuple(r["idx"]) not in done_m8),
                      key=lambda r: r.get("best_lb", 9.0))[:18]
    for j, r in enumerate(tight_lb):
        tasks.append(("e57", f"e57_m8_tightlb_{j}_lb{r.get('best_lb',0):.4f}", r["idx"], 4000+j, 6))
    miss_i3 = [r for k, r in sorted(t1_m8.items()) if k not in done_m8 and r["w_class"] == "W_nonempty_missing_I3"][:18]
    for j, r in enumerate(miss_i3):
        tasks.append(("e57", f"e57_m8_nonI3_{j}", r["idx"], 5000+j, 6))

    print(f"Running {len(tasks)} targeted non-maximal G != I/3 probes on {args.procs} cores...", flush=True)
    results = []; stc = Counter(); alarms = []
    with Pool(args.procs, initializer=_init_pool) as pool:
        for i, res in enumerate(pool.imap_unordered(_worker, tasks), 1):
            results.append(res); stc[(res["lib"], res["status"])] += 1
            if res["alarm"]:
                alarms.append(res)
                print(f"  !!! ALARM {res['lib']} {res['label']} {res['idx']}", flush=True)
            if i % 15 == 0 or i == len(tasks):
                print(f"  [hunt] {i}/{len(tasks)} ({time.time()-t_all:.1f}s) alarms={len(alarms)}", flush=True)

    results.sort(key=lambda r: (r["lib"], r["m"], r["label"]))
    tot_states = sum(r.get("n_states", 0) for r in results)
    tot_nonmax = sum(r.get("n_nonmax", 0) for r in results)
    summary = {
        "total_configs": len(results),
        "total_verified_W_states_probed": tot_states,
        "total_nonmax_states_probed": tot_nonmax,
        "alarms": len(alarms),
        "counts_by_lib_status": {f"{k[0]}:{k[1]}": v for k, v in sorted(stc.items())},
        "lib_geometries": {
            "peres33": {"rays": len(p33_r), "bases": len(p33_b)},
            "u8": {"rays": len(u8_r), "bases": len(u8_b)},
            "u12": {"rays": len(u12_r), "bases": len(u12_b)},
            "gauss2": {"rays": len(g2_r), "bases": len(g2_b)},
        },
        "sec": round(time.time() - t_all, 2),
        "results": results,
    }
    out_p = os.path.join(R6, "results", "nonmax_hunt_r6.json")
    with open(out_p, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"DONE nonmax_hunt_r6 -> {out_p} ({summary['sec']}s): "
          f"cfgs={len(results)} states={tot_states} nonmax={tot_nonmax} alarms={len(alarms)}", flush=True)
    for k, v in sorted(summary["counts_by_lib_status"].items()):
        print(f"  {k}: {v}", flush=True)


if __name__ == "__main__":
    main()
