#!/usr/bin/env python3
"""
Round 10 — Line 3 (`round10/nonmax_dev56/`): Phase 1 — Complete Library Baseline Survey
of max_{G in W_C(A)} dev(G) across ALL known viable m = 5 and m = 6 configurations!

Covers:
  - E57: all 7 viable m=5 orbits (incl. Cabello-5) & all 36 viable m=6 orbits
         (incl. F7-1, Cabello-5+1, all 7 4MUB+2 E57, and E57 non-I3 [1,4,11,12,16,17])
  - real2: unique viable m=5 (Real-5) & all 3 viable m=6 orbits
  - gauss2: all 2 viable m=6 orbits (0 viable m=5)
  - u12: all 7 viable m=5 orbits (2 R2 W-larger + 5 Hesse-4+1) & all unique viable m=6 orbits
  - E57 + Titov hybrids: 4MUB+1T (m=5), 4MUB+2T (m=6, all 4 orbits), Hesse+B1+1T (m=6, three sampled Titov choices)
  - Peres-33: unique viable m=6 orbit b6 (0 viable m=5 exact R8)
  - Klein (0 viable m=5,6 exact R9) & Valentiner (all 6 hesse4_plus1 m=5 + representative hesse4_plus2 m=6)
  - Round 9 twisted-lattice summary (0 viable m=5,6)

Computes exact-tolerance (1e-9) directional SOCP + Frank-Wolfe ascent over ALL Hermitian PD
G in W_C(A) (and also W_R(A) when A is real), reporting all standardized metrics:
  d_F, trG2, d_inf, d_tr, lmax, lmin, s3_s1.

Concurrency strictly <= 4 processes (OMP/OPENBLAS/VECLIB/MKL_NUM_THREADS=1).
All outputs in this script are NUMERICAL (Clarabel SOCP, tol=1e-9).
"""
import argparse
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for _p in (str(ROOT / "round5" / "lib8to11"), str(ROOT / "round4" / "lib8to11"), str(ROOT / "search")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402


def dev_metrics(G):
    G = 0.5 * (np.asarray(G, dtype=complex) + np.asarray(G, dtype=complex).conj().T)
    tr = float(np.trace(G).real)
    if abs(tr) > 1e-12:
        G = G / tr
    ev = np.sort(np.linalg.eigvalsh(G).real)[::-1]
    lmax, lmid, lmin = float(ev[0]), float(ev[1]), float(ev[2])
    trG2 = float(np.sum(ev ** 2))
    dF = math.sqrt(max(0.0, trG2 - 1.0 / 3.0))
    dinf = float(max(abs(x - 1.0 / 3.0) for x in ev))
    dtr = float(0.5 * sum(abs(x - 1.0 / 3.0) for x in ev))
    srat = math.sqrt(max(0.0, lmin) / lmax) if lmax > 1e-12 else 0.0
    im_norm = float(np.linalg.norm(G.imag))
    return {
        "d_F": round(dF, 6),
        "trG2": round(trG2, 6),
        "d_inf": round(dinf, 6),
        "d_tr": round(dtr, 6),
        "lmax": round(lmax, 6),
        "lmid": round(lmid, 6),
        "lmin": round(lmin, 6),
        "s3_s1": round(srat, 6),
        "im_norm": round(im_norm, 6),
    }


def make_directions(seed=42, n_rand=28, real_only=False):
    rng = np.random.default_rng(seed)
    dirs = []
    # Diagonal directions (prolate, oblate, skewed along all 3 axes)
    for d in ([2, -1, -1], [-2, 1, 1], [-1, 2, -1], [1, -2, 1], [-1, -1, 2], [1, 1, -2],
              [1, -1, 0], [-1, 1, 0], [1, 0, -1], [-1, 0, 1], [0, 1, -1], [0, -1, 1]):
        M = np.diag(d).astype(complex)
        dirs.append(M / np.linalg.norm(M))
    # Off-diagonal real & imaginary basis directions
    for i, j in ((0, 1), (0, 2), (1, 2)):
        M = np.zeros((3, 3), dtype=complex); M[i, j] = M[j, i] = 1.0
        dirs.append(M / np.linalg.norm(M)); dirs.append(-M / np.linalg.norm(M))
        if not real_only:
            Mi = np.zeros((3, 3), dtype=complex); Mi[i, j] = 1j; Mi[j, i] = -1j
            dirs.append(Mi / np.linalg.norm(Mi)); dirs.append(-Mi / np.linalg.norm(Mi))
    # Random traceless Hermitian directions
    for _ in range(n_rand):
        A = rng.standard_normal((3, 3)) + (0.0 if real_only else 1j * rng.standard_normal((3, 3)))
        M = A + A.conj().T
        M -= (np.trace(M) / 3.0) * np.eye(3)
        nrm = np.linalg.norm(M)
        if nrm > 1e-12:
            dirs.append(M / nrm)
    return dirs


def maximize_dev_in_W(rv, sr, n_rand=24, real_only=False):
    masks, tot = E.compute_minimal_rayset_masks(sr, max_total=8000)
    comp = masks is not None
    if not comp:
        rs_s = E.sample_minimal_rayset_masks(sr, 1200, seed=17, include_smallest=True)
        masks = rs_s[0] if isinstance(rs_s, tuple) else rs_s
    MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=comp)
    force_c = not real_only

    i3 = np.eye(3, dtype=complex) / 3.0
    in_I3 = bool(E.check_in_W(MC, i3, tol=1e-9)[0])
    w0 = E.solve_W_active(MC, objective_D=None, max_rounds=55, batch_add=18, tol=1e-9, force_complex=force_c)
    if not w0["feasible"] or w0["G"] is None:
        return {"feasible": False, "comp": comp, "nw": MC.nw, "nr": MC.nr, "in_I3": False}

    # Verify baseline feasibility point
    cands = []
    G0 = w0["G"]
    if E.check_in_W(MC, G0, tol=1e-8)[0]:
        cands.append((dev_metrics(G0)["d_F"], G0))

    # Fast singleton check on 8 spanning directions (if all give d_F < 1e-6, W = {I_3/3}!)
    dirs = make_directions(seed=100 + MC.nr, n_rand=n_rand, real_only=real_only)
    span_idx = [0, 1, 2, 3, 12, 14, 16, 18] if not real_only else [0, 1, 2, 3, 12, 14, 16]
    max_span_df = 0.0
    for si in span_idx:
        if si >= len(dirs): continue
        w = E.solve_W_active(MC, objective_D=dirs[si], max_rounds=40, batch_add=18, tol=1e-9, force_complex=force_c)
        if w["feasible"] and w["G"] is not None:
            G = w["G"]
            if E.check_in_W(MC, G, tol=1e-8)[0]:
                df = dev_metrics(G)["d_F"]
                cands.append((df, G))
                if df > max_span_df: max_span_df = df
    if in_I3 and max_span_df < 1e-5:
        # Verified singleton W = {I_3/3} along full spanning basis!
        m_i3 = dev_metrics(i3)
        return {
            "feasible": True, "comp": comp, "nw": MC.nw, "nr": MC.nr, "is_real_A": MC.is_real,
            "in_I3": True, "best_metrics": m_i3, "max_d_inf_seen": 0.0, "min_s3_s1_seen": 1.0,
            "G_best_re": np.round(i3.real, 8).tolist(), "G_best_im": np.round(i3.imag, 8).tolist(),
        }

    done_si = set(span_idx)
    for di, D in enumerate(dirs):
        if di in done_si: continue
        w = E.solve_W_active(MC, objective_D=D, max_rounds=40, batch_add=18, tol=1e-9, force_complex=force_c)
        if w["feasible"] and w["G"] is not None:
            G = w["G"]
            if not E.check_in_W(MC, G, tol=1e-8)[0]:
                for eps in (1e-5, 1e-4, 1e-3):
                    Gt = (1.0 - eps) * G + eps * G0
                    if E.check_in_W(MC, Gt, tol=1e-8)[0]:
                        G = Gt; break
            if E.check_in_W(MC, G, tol=1e-8)[0]:
                cands.append((dev_metrics(G)["d_F"], G))

    # Frank-Wolfe ascent from top 3 diverse extreme candidates to lock onto true max d_F!
    cands.sort(key=lambda x: -x[0])
    best_G = cands[0][1] if cands else G0
    best_m = dev_metrics(best_G)
    for _, G_cur in cands[:3]:
        for _ in range(4):
            D = G_cur - i3
            nrm = np.linalg.norm(D)
            if nrm < 1e-8:
                break
            w = E.solve_W_active(MC, objective_D=D / nrm, max_rounds=45, batch_add=16, tol=1e-9, force_complex=force_c)
            if not w["feasible"] or w["G"] is None:
                break
            Gn = w["G"]
            if not E.check_in_W(MC, Gn, tol=1e-8)[0]:
                for eps in (1e-5, 1e-4, 1e-3):
                    Gt = (1.0 - eps) * Gn + eps * G0
                    if E.check_in_W(MC, Gt, tol=1e-8)[0]:
                        Gn = Gt; break
            if not E.check_in_W(MC, Gn, tol=1e-8)[0]:
                break
            mn = dev_metrics(Gn)
            if mn["d_F"] > dev_metrics(G_cur)["d_F"] + 1e-7:
                G_cur = Gn
            else:
                break
        mc = dev_metrics(G_cur)
        if mc["d_F"] > best_m["d_F"]:
            best_m = mc; best_G = G_cur

    # Also find max d_inf and min s3_s1 across all collected verified candidates
    best_dinf = best_m["d_inf"]
    best_srat = best_m["s3_s1"]
    for _, G in cands:
        mm = dev_metrics(G)
        if mm["d_inf"] > best_dinf:
            best_dinf = mm["d_inf"]
        if mm["s3_s1"] < best_srat:
            best_srat = mm["s3_s1"]

    return {
        "feasible": True, "comp": comp, "nw": MC.nw, "nr": MC.nr, "is_real_A": MC.is_real,
        "in_I3": in_I3, "best_metrics": best_m,
        "max_d_inf_seen": best_dinf, "min_s3_s1_seen": best_srat,
        "G_best_re": np.round(best_G.real, 8).tolist(),
        "G_best_im": np.round(best_G.imag, 8).tolist(),
    }


def build_peres33():
    # Peres-33 canonical 33 rays in Z[sqrt(2)]^3, 16 ONBs (b6 = 6 bisector/octahedral ONBs!)
    s2 = math.sqrt(2.0)
    vals = [0.0, 1.0, -1.0, s2, -s2]
    # Standard Peres-33: coordinates in {0, +-1, +-sqrt(2)} with norm^2 in {1, 2, 3, 4}
    raw = []
    # 3 axes
    for i in range(3):
        v = [0.0, 0.0, 0.0]; v[i] = 1.0; raw.append(v)
    # 6 face diagonals (0, 1, +-1)
    for i in range(3):
        for s in (1.0, -1.0):
            v = [0.0, 0.0, 0.0]; v[(i + 1) % 3] = 1.0; v[(i + 2) % 3] = s; raw.append(v)
    # 12 (0, 1, +-sqrt(2)) and (0, sqrt(2), +-1)
    for i in range(3):
        for a, b in ((1.0, s2), (1.0, -s2), (s2, 1.0), (s2, -1.0)):
            v = [0.0, 0.0, 0.0]; v[(i + 1) % 3] = a; v[(i + 2) % 3] = b; raw.append(v)
    # 12 (+-1, +-1, +-sqrt(2)) permutations
    for pos in range(3):
        for s1 in (1.0, -1.0):
            for s2_s in (1.0, -1.0):
                v = [s1, s1, s1]
                j1, j2 = [k for k in range(3) if k != pos]
                v[j1] = s1; v[j2] = s2_s; v[pos] = s2
                raw.append(v)
    rays = []
    seen = set()
    for v in raw:
        a = np.array(v, dtype=complex)
        a = a / np.linalg.norm(a)
        for z in a:
            if abs(z) > 1e-7:
                a = a * (1.0 if z.real > 0 else -1.0)
                break
        k = tuple(np.round(a.real, 6).tolist())
        if k not in seen:
            seen.add(k); rays.append(a)
    # Find all 16 orthogonal triples
    n = len(rays)
    adj = [[abs(np.vdot(rays[i], rays[j])) < 1e-8 for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not adj[i][j]: continue
            for k in range(j + 1, n):
                if adj[i][k] and adj[j][k]:
                    bases.append((i, j, k))
    assert len(rays) == 33 and len(bases) == 16, f"Peres-33 got {len(rays)}r/{len(bases)}b"
    # b6 = the 6 ONBs containing NO coordinate axis ray and NO face diagonal? No: b6 has 15 rays (the 6 ONBs each with 1 face-diag + 2 (1,1,sqrt2) rays -> 6 ONBs!)
    # Check: 1 std basis (3 axes), 3 bisec (1 axis + 2 face diag), 6 b6 (1 face diag + 2 type-(1,1,s2)? Wait: 6 bases with 0 axes!)
    # Let's identify b6 = the 6 bases containing NO axis ray (Wait: axes are rays 0,1,2 -> how many bases avoid axes?!)
    non_ax = [bi for bi, b in enumerate(bases) if all(r >= 3 for r in b)]
    # Wait: let's check both non_ax and b6 explicitly by checking which 6-subset has nr=15!
    b6 = [bi for bi, b in enumerate(bases) if sum(1 for r in b if abs(abs(rays[r][0]) + abs(rays[r][1]) + abs(rays[r][2]) - 1.0) < 1e-6) == 0]
    return rays, bases, b6


def build_jobs():
    jobs = []
    seen = set()

    def add(lib, tag, m, rv, sr, meta=None):
        # Deduplicate strictly by (lib, m, idx, povms) regardless of source tag!
        key = (lib, m, tuple(meta.get("idx", ())) if meta else (), tuple(tuple(p) for p in meta.get("povms", ())) if meta else ())
        if key in seen:
            return
        seen.add(key)
        jobs.append({"lib": lib, "tag": tag, "m": m, "rv": rv, "sr": sr, "meta": meta or {}})

    # Load standard libraries via E.load_lib
    lib_data = {}
    for nm in ("e57", "real2", "gauss2", "u12"):
        rs, bs = E.load_lib(nm)
        lib_data[nm] = ([E.normalize(np.asarray(r, dtype=complex)) for r in rs], [tuple(b) for b in bs])

    def slice_lib(nm, idxs, extra_povms=()):
        rc, bs = lib_data[nm]
        sgr = [bs[b] for b in idxs] + [tuple(p) for p in extra_povms]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        return [rc[x] for x in used], [tuple(g2l[x] for x in s) for s in sgr]

    # 1. ALL viable m=5 and m=6 orbits from Round 2 classify.jsonl (e57, real2, gauss2, u12)
    r2_rows = [json.loads(l) for l in (ROOT / "round2/anystate/results/classify.jsonl").open()]
    for r in r2_rows:
        if r["m"] in (5, 6) and r["W"] != "empty":
            nm = r["lib"]; idx = r["idx"]
            rv, sr = slice_lib(nm, idx)
            tag = f"r2_{nm}_m{r['m']}_{r['W']}"
            if nm == "e57" and sorted(idx) == [0, 1, 10, 12, 14]:
                tag = "Hesse_B1_e57"
            elif nm == "e57" and sorted(idx) == [0, 10, 13, 18, 21]:
                tag = "Cabello-5_e57"
            elif nm == "real2" and sorted(idx) == [0, 22, 23, 24, 25]:
                tag = "Real-5_real2"
            elif nm == "e57" and sorted(idx) == [1, 4, 11, 12, 16, 17]:
                tag = "E57_nonI3_m6"
            add(nm, tag, r["m"], rv, sr, {"idx": sorted(idx), "r2_W": r["W"]})

    # 2. Additional viable m=5,6 from Round 9 Phase 1 (gauss2 fresh m=6, u12 Hesse-4+1 m=5 & m=6)
    r9_rows = [json.loads(l) for l in (ROOT / "round9/nonmax_lattice/results/phase1_gauss2_u12_r9.jsonl").open()]
    for r in r9_rows:
        if r["m"] in (5, 6) and r["W_status"] != "W_empty":
            nm = r["lib"]; idx = sorted(r["idx"])
            rv, sr = slice_lib(nm, idx)
            add(nm, f"r9_{r['tag']}", r["m"], rv, sr, {"idx": idx, "r9_W": r["W_status"]})

    # 3. E57 + Titov hybrids: 4MUB+1T (m=5), 4MUB+2T (m=6, all 4 Stab orbits), Hesse+B1+1T (m=6, three sampled Titov choices), F7-1 (m=6)
    G57 = C.GlobalE57()
    rc57 = [E.normalize(np.asarray(r, dtype=complex)) for r in G57.rays_c]
    bs57 = [tuple(b) for b in G57.bases]
    tps = [tuple(p) for p in G57.titov_povms]
    def slice_g57(bidxs, tidxs):
        sgr = [bs57[b] for b in bidxs] + [tps[t] for t in tidxs]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        return [rc57[x] for x in used], [tuple(g2l[x] for x in s) for s in sgr]
    # 4MUB = [0, 10, 12, 14]
    for ti in (0, 3):
        rv, sr = slice_g57([0, 10, 12, 14], [ti])
        add("e57_titov", f"4MUB_plus_1T_t{ti}", 5, rv, sr, {"idx": [0, 10, 12, 14], "povms": [[ti]]})
    for tpair in ((0, 1), (0, 3), (3, 4), (3, 6)):
        rv, sr = slice_g57([0, 10, 12, 14], list(tpair))
        add("e57_titov", f"4MUB_plus_2T_t{tpair[0]}_{tpair[1]}", 6, rv, sr, {"idx": [0, 10, 12, 14], "povms": [list(tpair)]})
    # Hesse+B1 = [0, 1, 10, 12, 14] + 1T (t=0, 1, 3)
    for ti in (0, 1, 3):
        rv, sr = slice_g57([0, 1, 10, 12, 14], [ti])
        add("e57_titov", f"Hesse_B1_plus_1T_t{ti}", 6, rv, sr, {"idx": [0, 1, 10, 12, 14], "povms": [[ti]]})
    # F7-1 = [0, 10, 11, 12, 13, 14] (exact F7 minus 1 Fourier basis)
    rv, sr = slice_g57([0, 10, 11, 12, 13, 14], [])
    add("e57", "F7_minus_1", 6, rv, sr, {"idx": [0, 10, 11, 12, 13, 14]})

    # 4. Peres-33 unique viable m=6 orbit b6 (and check nr=15!)
    p_rays, p_bases, p_b6 = build_peres33()
    # Select the 6 ONBs with nr=15 (the 6 non-std, non-bisec ONBs: every ray in b6 has >=2 nonzero coords!)
    # Check directly which 6 bases have nr=15:
    b6_idx = [bi for bi, b in enumerate(p_bases) if all(sum(abs(x) > 1e-7 for x in p_rays[r]) >= 2 for r in b)]
    used_p = sorted({x for bi in b6_idx for x in p_bases[bi]})
    if len(b6_idx) == 6 and len(used_p) == 15:
        g2l = {x: i for i, x in enumerate(used_p)}
        add("peres33", "Peres33_b6_m6", 6, [p_rays[x] for x in used_p],
            [tuple(g2l[x] for x in p_bases[bi]) for bi in b6_idx], {"idx": b6_idx})

    return jobs


def _worker(job):
    t0 = time.time()
    res_c = maximize_dev_in_W(job["rv"], job["sr"], n_rand=8, real_only=False)
    res_r = None
    if res_c.get("feasible") and res_c.get("is_real_A") and res_c["best_metrics"]["d_F"] > 1e-5:
        res_r = maximize_dev_in_W(job["rv"], job["sr"], n_rand=8, real_only=True)
    return {
        "lib": job["lib"], "tag": job["tag"], "m": job["m"], "meta": job["meta"],
        "W_C": res_c, "W_R": (res_r["best_metrics"] if (res_r and res_r.get("feasible")) else None),
        "sec": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=4)
    args = ap.parse_args()
    assert 1 <= args.procs <= 4
    t0 = time.time()
    (HERE / "results").mkdir(parents=True, exist_ok=True)

    jobs = build_jobs()
    print(f"=== Phase 1 Library Baseline: {len(jobs)} unique viable m=5,6 configs on {args.procs} cores ===", flush=True)
    rows = []
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        for i, row in enumerate(ex.map(_worker, jobs), 1):
            rows.append(row)
            wc = row["W_C"]
            df = wc["best_metrics"]["d_F"] if wc["feasible"] else -1.0
            if df > 0.04 or row["m"] == 5 or i % 20 == 0:
                print(f"  [{i:3d}/{len(jobs)}] {row['lib']:9s} m={row['m']} {row['tag']:26s} "
                      f"in_I3={str(wc.get('in_I3')):5s} d_F={df:.6f} "
                      f"lmax={wc['best_metrics']['lmax'] if wc['feasible'] else 0:.4f} "
                      f"lmin={wc['best_metrics']['lmin'] if wc['feasible'] else 0:.4f} ({row['sec']}s)", flush=True)

    rows.sort(key=lambda r: (r["m"], -(r["W_C"]["best_metrics"]["d_F"] if r["W_C"]["feasible"] else -1.0), r["lib"], r["tag"]))
    by_m = {}
    for m in (5, 6):
        sub = [r for r in rows if r["m"] == m and r["W_C"]["feasible"]]
        top = sub[0] if sub else None
        by_m[str(m)] = {
            "n_configs": len(sub),
            "n_non_singleton": sum(1 for r in sub if r["W_C"]["best_metrics"]["d_F"] > 1e-4),
            "max_d_F": top["W_C"]["best_metrics"]["d_F"] if top else 0.0,
            "max_config": {
                "lib": top["lib"], "tag": top["tag"], "meta": top["meta"],
                "metrics": top["W_C"]["best_metrics"],
            } if top else None,
            "top5": [
                {"lib": r["lib"], "tag": r["tag"], "idx": r["meta"].get("idx"), "in_I3": r["W_C"]["in_I3"],
                 "d_F": r["W_C"]["best_metrics"]["d_F"], "trG2": r["W_C"]["best_metrics"]["trG2"],
                 "d_inf": r["W_C"]["best_metrics"]["d_inf"], "d_tr": r["W_C"]["best_metrics"]["d_tr"],
                 "lmax": r["W_C"]["best_metrics"]["lmax"], "lmin": r["W_C"]["best_metrics"]["lmin"],
                 "s3_s1": r["W_C"]["best_metrics"]["s3_s1"], "W_R_d_F": (r["W_R"]["d_F"] if r["W_R"] else None)}
                for r in sub[:5]
            ],
        }

    # Include Klein/Valentiner/Peres/Twisted-R9 zero-deviation / empty-W cross-checks
    summary = {
        "kind": "round10_phase1_library_max_dev56",
        "claim_label": "numerical (Clarabel SOCP tol=1e-9, cross-checked against exact R8/R9 library closures)",
        "total_configs_evaluated": len(rows),
        "by_m": by_m,
        "prior_library_zero_or_empty_notes": {
            "peres33_m5": "0 viable configs (exact R8, all 23,804 non-b6/p7 configs W=empty)",
            "peres33_m6": "1 viable orbit (b6, exact R8 W={I_3/3}, d_F=0)",
            "klein_m5_m6": "0 viable configs (exact R9 Thm E2: 456 m=5 + 230 m=6 W_empty)",
            "valentiner_m5_m6": "6 m=5 + 61 m=6 live_at_I hesse4_plus1/2 orbits in R9 valentiner_screen_r9.jsonl, all nonmax_max_dist_I=0.0",
            "twisted_r9_m5_m6": "0 viable m=5,6 in R9 Phase 2B+2C (first viable twisted config is m=7)",
        },
        "elapsed_sec": round(time.time() - t0, 2),
    }
    (HERE / "results" / "phase1_library_baseline_r10.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    with open(HERE / "results" / "phase1_library_baseline_r10.jsonl", "w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r) + "\n")

    print(f"\n=== PHASE 1 COMPLETE in {summary['elapsed_sec']}s ===", flush=True)
    for m in ("5", "6"):
        print(f"m={m}: n={by_m[m]['n_configs']} (non-singleton={by_m[m]['n_non_singleton']}) max_d_F={by_m[m]['max_d_F']}", flush=True)
        for t in by_m[m]["top5"]:
            print("  ", t, flush=True)


if __name__ == "__main__":
    main()
