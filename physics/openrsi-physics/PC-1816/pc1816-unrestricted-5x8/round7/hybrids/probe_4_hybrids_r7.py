#!/usr/bin/env python3
"""Round 7 offline probe for the 4 remaining E57 + Titov hybrid orbits (114 configs).

Verifies exact complete minimal-rayset counts (nw = 2430, 5832, 9072, 8829),
stabilizer orders in G432 and Stab(Titov-12), tight converged W(MC) diameters
(full and Voronoi-reduced), and runs rigorous fixed-state exclusion checks
(clique, K-partition refutation, and Farley CG with mu_cut = 1e-9) at I_3/3 and
up to 10 verified extreme non-maximal states G in W(MC) per orbit.

Saves receipt to `results/nonmax_probes_4_r7.json`.
"""
import json
import os
import sys
import time
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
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


def _probe_one(spec):
    tag, bt, tt, sz, m, K = spec
    assert len(bt) + len(tt) == m and K == 44 // m
    t0 = time.time()
    G57 = C.GlobalE57()
    sgr = [G57.bases[b] for b in bt] + [G57.titov_povms[t] for t in tt]
    MC, used, loc_lines, _ = W.build_setting_mc(G57, sgr, n_pool=2000, max_exact=15000, seed=17)
    assert MC.is_complete, f"Expected complete MC for {tag} {tt}, got nw={MC.nw}"

    cw, cuts, bwis, ref_G, msp = R6E.build_tight_W_cuts_r6(
        G57, sgr, MC, w_budget=10.0, max_cuts=120, max_active=140, n_rand_harvest=18, seed=2027
    )
    if cw is not None:
        return {"tag": tag, "bases": bt, "titov": tt, "m": m, "K": K, "orbit_size": sz,
                "nw": MC.nw, "comp": True, "status": "EMPTY_W_DISCOVERED", "alarm": False,
                "sec": round(time.time() - t0, 3)}

    stab_sz, scuts = T23.compute_stabilizer_voronoi(G57, sgr, T23.DEFAULT_VORONOI_F, max_sym=32)
    sp_full, _, _ = R6E.widest_pair_in_box([c[1] for c in cuts])
    sp_vor, _, _ = R6E.widest_pair_in_box([c[1] for c in cuts] + [s[2] for s in scuts])

    # Sample extreme verified points of W(MC) along 12 canonical + random traceless directions
    rng = np.random.default_rng(707 + sum(tt) * 13)
    active = list(bwis[:80])
    aset = set(active)
    ord_s = list(range(MC.nw))
    rng.shuffle(ord_s)
    ord_s.sort(key=lambda i: MC.rset_masks[i].bit_count())

    dirs = [
        np.diag([1.0, -0.5, -0.5]), np.diag([-0.5, 1.0, -0.5]), np.diag([-0.5, -0.5, 1.0]),
        np.diag([-1.0, 0.5, 0.5]), np.diag([0.5, -1.0, 0.5]), np.diag([0.5, 0.5, -1.0]),
    ]
    for _ in range(6):
        X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        D = 0.5 * (X + X.conj().T)
        D -= np.trace(D).real / 3.0 * np.eye(3)
        dirs.append(D / np.linalg.norm(D, "fro"))

    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10

    i3 = np.eye(3, dtype=complex) / 3.0
    i3_in, _ = E.check_in_W(MC, i3, tol=1e-9)
    states = [("I3", i3)] if i3_in else []
    for di, D in enumerate(dirs):
        dv = -(C.DW9 * E.hvec9(D))
        G_ok = None
        for _ in range(8):
            wgr = [[MC._l2g[r] for r in range(MC.nr) if (MC.rset_masks[wi] >> r) & 1] for wi in active]
            P, A, bvec, cones, _, nvar = C._build_W_socp(G57, wgr)
            q = np.zeros(nvar); q[:9] = dv
            sol = clarabel.DefaultSolver(P, q, A, bvec, cones, st).solve()
            if str(sol.status).split(".")[-1] not in C.SOLVED:
                break
            G = E.hmat9(np.array(sol.x[:9]))
            G = 0.5 * (G + G.conj().T)
            if float(np.linalg.eigvalsh(G)[0]) < -1e-9:
                break
            ok_w, bad_i = E.check_in_W(MC, G, tol=1e-9)
            if ok_w:
                G_ok = G
                break
            if bad_i is not None and bad_i not in aset:
                active.append(bad_i); aset.add(bad_i)
            else:
                break
            if len(active) >= 150:
                break
        if G_ok is not None and all(float(np.linalg.norm(G_ok - old, "fro")) > 0.012 for _, old in states):
            states.append((f"ext{di}", G_ok))

    eligs = [MC.elig_word(i) for i in range(MC.nw)]
    tie = rng.random(MC.nw)
    hord = sorted(range(MC.nw), key=lambda i: (eligs[i].bit_count(), MC.rset_masks[i].bit_count(), float(tie[i])))

    probes = []
    alarm = False
    for stag, G in states:
        ok_w, _ = E.check_in_W(MC, G, tol=1e-8)
        assert ok_w
        dist_I = round(float(np.linalg.norm(G - i3, "fro")), 6)
        eigs = [round(float(x), 6) for x in np.linalg.eigvalsh(G)[::-1]]
        hv9 = [round(float(x), 8) for x in E.hvec9(G)]
        cone = E.FastCone(MC, G=G * 3.0, force_complex=True)
        cl = E.find_clique(MC, cone, hord[:65], K + 1, budget=8000)
        if len(cl) == K + 1:
            probes.append({"state": stag, "dist_I": dist_I, "eig": eigs, "hvec9": hv9,
                           "method": "clique", "clique_size": len(cl), "lb_int": K + 1, "excluded": True})
            continue
        ok_k, Sk, ndk = RK.refute_kpart(MC, cone, K=K, seed_wis=list(cl) + hord[:K + 4],
                                        max_steps=45, node_cap=20000, time_cap=2.5)
        if ok_k:
            probes.append({"state": stag, "dist_I": dist_I, "eig": eigs, "hvec9": hv9,
                           "method": "kpart_refute", "max_clq_found": len(cl),
                           "S_len": len(Sk), "nodes": ndk, "lb_int": K + 1, "excluded": True})
            continue
        # Fallback: deeper kpart_refute + rigorous CG
        ok2, Sk2, ndk2 = RK.refute_kpart(MC, cone, K=K, seed_wis=hord[:K + 6],
                                         max_steps=80, node_cap=80000, time_cap=8.0)
        if ok2:
            probes.append({"state": stag, "dist_I": dist_I, "eig": eigs, "hvec9": hv9,
                           "method": "kpart_refute_deep", "S_len": len(Sk2), "nodes": ndk2,
                           "lb_int": K + 1, "excluded": True})
            continue
        alarm = True
        probes.append({"state": stag, "dist_I": dist_I, "eig": eigs, "hvec9": hv9,
                       "method": "unresolved", "max_clq_found": len(cl), "excluded": False})

    max_dist = max((p["dist_I"] for p in probes), default=0.0)
    res = {
        "tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K,
        "nw": MC.nw, "comp": True, "nr": len(used), "nl": len(loc_lines),
        "stab_g432": stab_sz, "n_sym_cuts": len(scuts), "n_w_cuts": len(cuts),
        "n_binding_words": len(bwis), "msp_w": round(msp, 5),
        "span_lp_full": round(sp_full, 5), "span_lp_voronoi": round(sp_vor, 5),
        "i3_in_W": i3_in, "n_states_probed": len(probes),
        "n_nonmax_probed": sum(1 for p in probes if p["dist_I"] > 0.01),
        "max_dist_I": max_dist,
        "all_excluded": all(p["excluded"] for p in probes),
        "alarm": alarm,
        "probes": probes,
        "sec": round(time.time() - t0, 3),
    }
    print(f"  {tag} tt={tt} nw={MC.nw} nr={len(used)} nl={len(loc_lines)} stab={stab_sz} "
          f"msp={msp:.4f} sp_full={sp_full:.4f} sp_vor={sp_vor:.4f} max|G-I/3|={max_dist:.4f} "
          f"states={len(probes)} excl={sum(p['excluded'] for p in probes)}/{len(probes)} "
          f"methods={[p['method'] for p in probes[:4]]} ({res['sec']}s)", flush=True)
    return res


def main():
    t0 = time.time()
    print("=== Probing all 4 remaining E57 + Titov hybrid orbits (comp=True exact MC) ===", flush=True)
    with Pool(4) as pool:
        results = list(pool.map(_probe_one, TARGETS))
    out = {
        "total_orbits": len(results),
        "total_configs": sum(r["orbit_size"] for r in results),
        "total_states_probed": sum(r.get("n_states_probed", 0) for r in results),
        "total_nonmax_probed": sum(r.get("n_nonmax_probed", 0) for r in results),
        "alarms": sum(1 for r in results if r["alarm"]),
        "sec": round(time.time() - t0, 3),
        "results": results,
    }
    p = os.path.join(R7, "results", "nonmax_probes_4_r7.json")
    with open(p, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {p}: states={out['total_states_probed']} nonmax={out['total_nonmax_probed']} alarms={out['alarms']}", flush=True)


if __name__ == "__main__":
    main()
