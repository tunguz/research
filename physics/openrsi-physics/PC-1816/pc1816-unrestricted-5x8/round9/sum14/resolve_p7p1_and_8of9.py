#!/usr/bin/env python3
"""Detailed resolution of:
1. Peres-33 p7 + 1 (all Aut(p7) orbits: b6_0, bisec_0, tet0): decide exact min = 6 vs 7 at I_3/3!
2. 8 of Cabello's 9 (E57 [1..8]): exact integer min at I_3/3 (7 vs 8 vs 9), clique size at I_3/3 & nonmax G in W!
3. 4 MUBs + 2 Titov POVMs (all 4 orbits): check W = {I_3/3} exactly (rank of tight single-word duals),
   exact clique size at I_3/3, and explicit 11-POVM cover structure!
4. F7 - 0: check W = empty!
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
import networkx as nx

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
import run_e57_kpart as RK
from cover import maximal_masks, milp_min_cover


def make_e57_mc(G57, b_idxs, t_idxs=()):
    raw_sets = [G57.bases[b] for b in b_idxs] + [G57.titov_povms[t] for t in t_idxs]
    used = sorted({r for s in raw_sets for r in s})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [G57.rays_c[r] for r in used]
    sridx = [tuple(rmap[r] for r in s) for s in raw_sets]
    return PC.build_mc_r8(rvecs, sridx, max_exact=20000), used, sridx


def check_W_singleton_I3(MC):
    """Test whether W(MC) = {I_3/3} by maximizing Tr(D G) over G in W(MC) along
    random and coordinate traceless Hermitian directions, AND checking span of tight
    traceless single-word duals H in K(w)^* with Tr(H) = 0."""
    # 1. Check support functions along 16 directions (6 diag + 10 random traceless)
    rng = np.random.default_rng(42)
    dirs = []
    for i in range(3):
        D = np.zeros((3, 3), dtype=complex); D[i, i] = 1.0
        dirs.append(D - np.eye(3) / 3.0)
        dirs.append(-(D - np.eye(3) / 3.0))
    for _ in range(12):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        D = (A + A.conj().T) / 2.0
        D -= np.trace(D).real * np.eye(3) / 3.0
        dirs.append(D / np.linalg.norm(D, "fro"))
    max_dev = 0.0
    shared_act = None
    i3 = np.eye(3, dtype=complex) / 3.0
    for D in dirs:
        r = E.solve_W_active(MC, objective_D=D, init_words=shared_act, max_rounds=40, batch_add=16, tol=1e-10)
        if r["feasible"] is not True:
            return {"status": f"infeasible_{r['feasible']}", "max_dev": None}
        shared_act = r["active"]
        G = r["G"]
        G = (G + G.conj().T) / 2.0
        G /= np.trace(G).real
        dev = float(np.linalg.norm(G - i3, "fro"))
        if dev > max_dev:
            max_dev = dev
    # 2. Check tight single-word duals at I_3/3: word_margin_dual returns (val, H) with val == 0 iff tight!
    cone = PC.make_cone_safe(MC)
    tight_h = []
    tight_ws = []
    for wi in range(MC.nw):
        val, H = cone.word_margin_dual(MC.rset_masks[wi])
        if abs(val) < 1e-7:
            # H is in K(w)^* and Tr(H I) = 0!
            tight_h.append(E.hvec9(H))
            tight_ws.append(wi)
    rk = int(np.linalg.matrix_rank(np.array(tight_h), tol=1e-6)) if tight_h else 0
    return {"max_dev_from_I3": round(max_dev, 9), "n_tight_words": len(tight_ws), "tight_dual_rank": rk}


def main():
    G57 = EC.GlobalE57()
    MUB4 = (0, 10, 12, 14)

    # ==== A. 4 MUBs + 2 Titov POVMs: W = {I_3/3}?, exact 11-clique?, exact 11-cover! ====
    print("=== A. 4 MUBs + 2 Titov POVMs (4 orbits) ===")
    for pair in [(0, 1), (0, 3), (3, 4), (3, 6)]:
        MC, used, sridx = make_e57_mc(G57, MUB4, pair)
        wcheck = check_W_singleton_I3(MC)
        cone = PC.make_cone_safe(MC)
        # Find exact clique size at I_3/3!
        eligs = [MC.elig_word(w) for w in range(MC.nw)]
        # Build pair graph on all minimal raysets
        Gbar = nx.Graph()
        Gbar.add_nodes_from(range(MC.nw))
        cache = {}
        for i in range(MC.nw):
            ei = eligs[i]
            for j in range(i + 1, MC.nw):
                eij = ei & eligs[j]
                ok = cache.get(eij)
                if ok is None:
                    ok = bool(cone.feasible(eij))
                    cache[eij] = ok
                if not ok:
                    Gbar.add_edge(i, j)
        clq, alpha = nx.max_weight_clique(Gbar, weight=None)
        # Check which Titov-12 POVMs + E57 bases cover MC!
        # Test all 12 Titov POVMs + 22 E57 bases as Bob settings!
        bob_cands = []
        for bi, b in enumerate(G57.bases):
            cov = MC.ALL
            for r in b:
                cov &= MC.hit_mask_vec(G57.rays_c[r])
            if cov:
                bob_cands.append((f"B{bi}", cov))
        for ti, tp in enumerate(G57.titov_povms):
            cov = MC.ALL
            for r in tp:
                cov &= MC.hit_mask_vec(G57.rays_c[r])
            if cov:
                bob_cands.append((f"T{ti}", cov))
        # Solve MILP over just Titov-12 + E57-22!
        cmasks = [c[1] for c in bob_cands]
        kv, sol = milp_min_cover(cmasks, MC.nw, time_limit=5.0)
        mask_to_name = {}
        for nm, m in bob_cands:
            mask_to_name.setdefault(m, []).append(nm)
        chosen = [mask_to_name[m][0] for m in sol] if sol else None
        print(f"  4MUB + T{pair}: nw={MC.nw} | W_check={wcheck} | exact_alpha={alpha} | E57+T12_cover={kv} {chosen}")

    # ==== B. 8 of Cabello's 9 (E57 [1..8]): exact integer min at I_3/3 + non-max cliques! ====
    print("\n=== B. 8 of Cabello's 9 (E57 [1..8]) ===")
    MC8, used8, sridx8 = make_e57_mc(G57, list(range(1, 9)))
    cone8 = PC.make_cone_safe(MC8)
    # 1. Exact clique size at I_3/3!
    el8 = [MC8.elig_word(w) for w in range(MC8.nw)]
    Gbar8 = nx.Graph()
    Gbar8.add_nodes_from(range(MC8.nw))
    cache8 = {}
    for i in range(MC8.nw):
        ei = el8[i]
        for j in range(i + 1, MC8.nw):
            eij = ei & el8[j]
            ok = cache8.get(eij)
            if ok is None:
                ok = bool(cone8.feasible(eij))
                cache8[eij] = ok
            if not ok:
                Gbar8.add_edge(i, j)
    clq8, alpha8 = nx.max_weight_clique(Gbar8, weight=None)
    print(f"  8of9 at I_3/3: exact clique size alpha = {alpha8}, sample = {sorted(clq8)}")
    # 2. Check exact integer min at I_3/3 using CG + ALL tight columns + E57 bases/Titov/trines!
    rc8 = PC.run_cg_rigorous(MC8, cone8, seed_proj=True, seed_greedy=60, seconds=15.0, return_cols=True)
    cols8 = list(rc8["cols"])
    # Also add all E57 bases & Titov POVMs as candidate columns!
    for bi, b in enumerate(G57.bases):
        cov = MC8.ALL
        for r in b:
            cov &= MC8.hit_mask_vec(G57.rays_c[r])
        if cov:
            cols8.append(cov)
    for ti, tp in enumerate(G57.titov_povms):
        cov = MC8.ALL
        for r in tp:
            cov &= MC8.hit_mask_vec(G57.rays_c[r])
        if cov:
            cols8.append(cov)
    cols8 = maximal_masks(cols8)
    kv8, sol8 = milp_min_cover(cols8, MC8.nw, time_limit=10.0)
    print(f"  8of9 at I_3/3: LP={rc8['best_lb']:.6f}..{rc8['lp_restricted']:.6f}, n_cols={len(cols8)}, MILP={kv8}")
    # Check exact 7-partition and 8-partition via tight_sets_and_splits / refute_kpart!
    ok7, S7, nd7 = RK.refute_kpart(MC8, cone8, K=7, seed_wis=sorted(clq8), max_steps=60, node_cap=40000, time_cap=10.0)
    print(f"  8of9 at I_3/3: kpart(K=7) refuted={ok7} (|S|={len(S7) if ok7 else 0}, nodes={nd7})")
    if ok7:
        ok8, S8, nd8 = RK.refute_kpart(MC8, cone8, K=8, seed_wis=sorted(clq8), max_steps=60, node_cap=40000, time_cap=10.0)
        print(f"  8of9 at I_3/3: kpart(K=8) refuted={ok8} (|S|={len(S8) if ok8 else 0}, nodes={nd8})")
    # Check which exact E57 bases / POVMs achieve kv8!
    if sol8:
        print(f"  8of9 MILP={kv8} columns:")
        for cm in sol8:
            Em = E.col_elig(MC8, cm)
            ext = PC.extract_povm_effects(cone8, Em)
            print(f"    col cov={cm.bit_count()}/{MC8.nw}, n_outcomes={ext['n_outcomes'] if ext else None}, comp_err={ext['comp_err'] if ext else None}")
    # Check if 7-clique persists over ALL W([1..8])?!
    # Wait: test extreme states of W([1..8]) for clique size!
    wst8, gs8 = PC.sample_extreme_W(MC8, n_dirs=12, seed=21)
    for gi, Gv in enumerate(gs8):
        c_g = PC.make_cone_safe(MC8, G=Gv)
        # Check whether the SAME I_3/3 7-clique is still a 7-clique at Gv, AND check fresh clique!
        same_ok = all(not c_g.feasible(el8[u] & el8[v]) for u, v in itertools.combinations(sorted(clq8), 2))
        hard_g = sorted(range(MC8.nw), key=lambda w: el8[w].bit_count())
        clq_g = E.find_clique(MC8, c_g, hard_g[:80], 7, budget=10000)
        print(f"  8of9 nonmax G#{gi} dI={np.linalg.norm(Gv-np.eye(3)/3,'fro'):.4f} eig={np.round(np.linalg.eigvalsh(Gv),4)}: same_7clq={same_ok}, fresh_clq_sz={len(clq_g)}")

    # ==== C. F7 - 0: check W = empty! ====
    print("\n=== C. F7 - 0 (drop coordinate basis I_3) ===")
    zeta = np.exp(1j * np.pi / 3.0); w = zeta ** 2
    F = np.array([[w ** (j * k) for k in range(3)] for j in range(3)], dtype=complex) / math.sqrt(3.0)
    f7_drop0 = [[(np.diag([1.0, 1.0, zeta ** b]) @ F)[:, k] for k in range(3)] for b in range(6)]
    rd0, sd0 = PC.dedup_setting_rays(f7_drop0)
    MC_f7d0 = PC.build_mc_r8(rd0, sd0, max_exact=20000)
    rw0 = E.solve_W_active(MC_f7d0, objective_D=None, max_rounds=40, batch_add=14, tol=1e-9)
    print(f"  F7 - 0: nr={MC_f7d0.nr} nw={MC_f7d0.nw} W_feasible={rw0['feasible']} active={len(rw0.get('active', []))}")

    # ==== D. Peres-33 p7 + 1 (check Aut(p7) orbits and exact min = 6 vs 7!) ====
    print("\n=== D. Peres-33 p7 + 1 (exact min = 6 vs 7 at I_3/3) ===")
    p7_path = os.path.join(ROOT, "round8", "hunt_alg_povm", "certs", "peres33_7x7_real_game_r8.json")
    d = json.loads(open(p7_path).read())
    s2 = math.sqrt(2.0)
    def z2_vec(v):
        return np.array([a + b * s2 for a, b in v], dtype=complex)
    p7 = [[z2_vec(r) for r in b] for b in d["alice_z2"]]
    b6 = [[z2_vec(r) for r in b] for b in d["bob_z2"][:6]]
    tet0 = [z2_vec(r) for r in d["bob_z2"][6]]
    bisec = [
        [np.array([1, 0, 0], dtype=complex), np.array([0, 1, 1], dtype=complex), np.array([0, 1, -1], dtype=complex)],
        [np.array([0, 1, 0], dtype=complex), np.array([1, 0, 1], dtype=complex), np.array([1, 0, -1], dtype=complex)],
        [np.array([0, 0, 1], dtype=complex), np.array([1, 1, 0], dtype=complex), np.array([1, -1, 0], dtype=complex)],
    ]
    # Verify Aut(p7) inside O(3, Z) acts transitively on b6 (6 bases) and bisec (3 bases)!
    # Check each of the 3 orbit representatives: b6_0, bisec_0, tet0
    for label, ext in [("b6_0", b6[0]), ("bisec_0", bisec[0]), ("tet0", tet0)]:
        rd, sd = PC.dedup_setting_rays(p7 + [ext])
        MC = PC.build_mc_r8(rd, sd, max_exact=20000)
        cone = PC.make_cone_safe(MC)
        el = [MC.elig_word(w) for w in range(MC.nw)]
        # Seed with b6 + tet0 columns!
        seeds = []
        for B in b6 + [tet0]:
            cov = MC.ALL
            for r in B:
                cov &= MC.hit_mask_vec(r)
            if cov:
                seeds.append(cov)
        # Check clique size using lowest-elig words!
        hard = sorted(range(MC.nw), key=lambda w: (el[w].bit_count(), MC.rset_masks[w].bit_count(), w))
        # Try finding a 7-clique!
        clq7 = E.find_clique(MC, cone, hard[:120], 7, budget=40000)
        print(f"  p7 + {label} (nr={MC.nr}, nl={MC.nl}, nw={MC.nw}): find_clique(7) len={len(clq7)}")
        if len(clq7) < 7:
            # Try broader pool & kpart(K=6)!
            clq7b = E.find_clique(MC, cone, hard[:300], 7, budget=80000)
            print(f"    broader find_clique(7) len={len(clq7b)}")
            # Run rigorous CG with b6+tet0 seeds + proj + greedy
            rc = PC.run_cg_rigorous(MC, cone, init_cols=seeds, seed_proj=True, seed_greedy=30,
                                    stop_lb=6.05, seconds=30.0, node_budget=40000, return_cols=True)
            print(f"    CG: status={rc['status']} lb={rc['best_lb']:.6f} lp_ub={rc['lp_restricted']} n_cols={rc['n_cols']} sec={rc['time']}")
            kv, _ = milp_min_cover(rc["cols"], MC.nw, time_limit=10.0) if rc.get("cols") else (None, None)
            print(f"    MILP={kv}")
            if rc["best_lb"] <= 6.01:
                ok6, S6, nd6 = RK.refute_kpart(MC, cone, K=6, seed_wis=list(clq7b) + hard[:12],
                                               max_steps=45, node_cap=25000, time_cap=10.0)
                print(f"    kpart(K=6) refuted={ok6} (|S|={len(S6) if ok6 else 0}, nodes={nd6})")


if __name__ == "__main__":
    main()
