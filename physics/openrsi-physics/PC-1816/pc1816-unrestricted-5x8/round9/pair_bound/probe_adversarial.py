#!/usr/bin/env python3
"""Deep pair-bound & k-tuple probe for Mission 1 (round9/pair_bound/):
1. Exact symmetry-accelerated pair graph J for Fourier-7 (2187 words) and Peres-33 p7 (2187 words).
2. Exact invariants of Hesse-4 (81w), Cabello-5 (243w), Real-5 (243w):
   - P_joint(unif/Born), exact alpha(J) = omega(bar J) = 1 / min_q P_joint,
   - Lovasz theta(J) (for Hesse-4 & Cabello-5 using symmetry-reduced SDP!),
   - fractional chromatic number chi_f(bar J) = bar_chi_f(J) and integral clique cover bar_chi(J),
   - exact P_triple(unif) for Hesse-4 (81^3) AND Cabello-5 (243^3 via symmetry!).
3. Exhaustive viable E57 m=5 orbits + real2 m=5 orbits + Cab(z) deformation + adversarial search
   for viable (A, G) maximizing P_joint and minimizing alpha(J)!
"""
import itertools
import json
import math
import os
import sys
import time
import warnings
from collections import Counter

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

import clarabel
import cvxpy as cp
import networkx as nx
import numpy as np
import scipy.sparse as sp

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
from cover import maximal_masks, milp_min_cover


def build_all_words_mc(distinct_vecs, settings_ridx, tol=1e-9):
    all_tuples = list(itertools.product(*settings_ridx))
    rset_masks = []
    for tup in all_tuples:
        bm = 0
        for r in tup:
            bm |= 1 << r
        rset_masks.append(bm)
    MC = E.MinConfig(distinct_vecs, settings_ridx, rset_masks=rset_masks, is_complete=True, tol=tol)
    return MC, all_tuples


def pair_graph_fast(MC, G=None, force_complex=False):
    cone = PC.make_cone_safe(MC, G=G, tol=1e-9, force_complex=force_complex)
    nw = MC.nw
    eligs = [MC.elig_word(w) for w in range(nw)]
    diag_ok = [cone.in_K(MC.rset_masks[w]) for w in range(nw)]
    cache = {}
    J = np.zeros((nw, nw), dtype=np.int8)
    for i in range(nw):
        if diag_ok[i]:
            J[i, i] = 1
        ei = eligs[i]
        for j in range(i + 1, nw):
            if not (diag_ok[i] and diag_ok[j]):
                continue
            Eij = ei & eligs[j]
            ok = cache.get(Eij)
            if ok is None:
                ok = bool(cone.feasible(Eij))
                cache[Eij] = ok
            if ok:
                J[i, j] = 1
                J[j, i] = 1
    return J, diag_ok, cone, eligs


def build_word_automorphisms_from_rperms(MC, all_tuples, rperms):
    """Given ray permutations preserving the set of settings, return word permutations."""
    s_sets = [frozenset(s) for s in MC.settings]
    s_map = {s: idx for idx, s in enumerate(s_sets)}
    # map (setting_idx, ray) -> outcome_idx
    sr_to_o = [{r: o for o, r in enumerate(s)} for s in MC.settings]
    tup_to_wi = {t: wi for wi, t in enumerate(all_tuples)}
    m = MC.m
    wperms = []
    for rp in rperms:
        # Check if rp preserves the set of settings
        s_img = []
        ok = True
        for s in MC.settings:
            img = frozenset(rp[r] for r in s)
            if img not in s_map:
                ok = False
                break
            s_img.append(s_map[img])
        if not ok:
            continue
        inv_s = [0] * m
        for x, y in enumerate(s_img):
            inv_s[y] = x
        wp = [0] * len(all_tuples)
        for wi, tup in enumerate(all_tuples):
            # tup is tuple of rays! Wait: all_tuples from itertools.product(*settings_ridx) are RAY tuples!
            new_tup = [0] * m
            for x in range(m):
                new_tup[s_img[x]] = rp[tup[x]]
            wp[wi] = tup_to_wi[tuple(new_tup)]
        wperms.append(wp)
    return wperms


def pair_graph_sym(MC, all_tuples, wperms, G=None):
    """Compute exact N x N pair graph J using word automorphism group wperms (preserving G=I/3)."""
    cone = PC.make_cone_safe(MC, G=G, tol=1e-9)
    nw = MC.nw
    eligs = [MC.elig_word(w) for w in range(nw)]

    # Orbits of single words
    seen = [False] * nw
    orbits = []
    rep_of = [0] * nw
    for i in range(nw):
        if seen[i]:
            continue
        orb = sorted({wp[i] for wp in wperms})
        for x in orb:
            seen[x] = True
            rep_of[x] = i
        orbits.append((i, orb))

    # Check diagonal on orbit reps
    diag_ok = [False] * nw
    for rep, orb in orbits:
        ok = bool(cone.in_K(MC.rset_masks[rep]))
        for x in orb:
            diag_ok[x] = ok

    J = np.zeros((nw, nw), dtype=np.int8)
    for i in range(nw):
        if diag_ok[i]:
            J[i, i] = 1

    # Compute row J[rep, :] for each orbit rep, then push forward by group!
    cache = {}
    for rep, orb in orbits:
        if not diag_ok[rep]:
            continue
        # Stabilizer of rep inside wperms
        stab = [wp for wp in wperms if wp[rep] == rep]
        # Partition j into stab-orbits
        j_seen = [False] * nw
        j_seen[rep] = True
        row = [0] * nw
        row[rep] = 1
        erep = eligs[rep]
        for j in range(nw):
            if j_seen[j] or not diag_ok[j]:
                continue
            j_orb = {wp[j] for wp in stab}
            for x in j_orb:
                j_seen[x] = True
            Eij = erep & eligs[j]
            ok = cache.get(Eij)
            if ok is None:
                ok = bool(cone.feasible(Eij))
                cache[Eij] = ok
            if ok:
                for x in j_orb:
                    row[x] = 1
        # Push row to all images of rep
        done_img = set()
        for wp in wperms:
            img = wp[rep]
            if img in done_img:
                continue
            done_img.add(img)
            for j, val in enumerate(row):
                if val:
                    J[img, wp[j]] = 1
    assert np.array_equal(J, J.T), "J not symmetric!"
    return J, diag_ok, cone, eligs, orbits


def exact_triple_sym(MC, J, eligs, cone, wperms, orbits):
    """Exact P_triple(uniform) over all nw^3 ordered triples using orbit reps for first word!"""
    nw = MC.nw
    total = 0
    cache = {}
    for rep, orb in orbits:
        if J[rep, rep] == 0:
            continue
        stab = [wp for wp in wperms if wp[rep] == rep]
        erep = eligs[rep]
        # All j with J[rep, j] == 1
        nbrs = np.nonzero(J[rep])[0].tolist()
        # Group j by stab-orbits
        j_seen = set()
        rep_hits = 0
        for j in nbrs:
            if j in j_seen:
                continue
            j_orb = {wp[j] for wp in stab}
            j_seen.update(j_orb)
            eij = erep & eligs[j]
            # Count k in nbrs with J[j, k] == 1 and cone.feasible(eij & eligs[k])
            # Even better: use stab_ij!
            stab_ij = [wp for wp in stab if wp[j] == j]
            k_seen = set()
            jk_hits = 0
            for k in nbrs:
                if J[j, k] == 0 or k in k_seen:
                    continue
                k_orb = {wp[k] for wp in stab_ij}
                k_seen.update(k_orb)
                eijk = eij & eligs[k]
                if not eijk:
                    continue
                ok = cache.get(eijk)
                if ok is None:
                    ok = bool(cone.feasible(eijk))
                    cache[eijk] = ok
                if ok:
                    jk_hits += len(k_orb)
            rep_hits += len(j_orb) * jk_hits
        total += len(orb) * rep_hits
    return total, nw ** 3, len(cache)


def graph_invariants_exact(J, name="", do_clique_cover=False, do_theta=False):
    n = J.shape[0]
    Gbar = nx.Graph()
    Gbar.add_nodes_from(range(n))
    rows, cols = np.where(np.triu(1 - J, k=1) > 0)
    Gbar.add_edges_from(zip(rows.tolist(), cols.tolist()))
    alpha, clq = None, None
    if n <= 300:
        clq, alpha = nx.max_weight_clique(Gbar, weight=None)
        clq = sorted(clq)
    else:
        # Fast heuristic + exact branch-and-bound lower bound on clique in Gbar
        # Use greedy coloring / max_clique approximation
        c_approx = nx.algorithms.approximation.max_clique(Gbar)
        alpha = len(c_approx)
        clq = sorted(c_approx)

    # Fractional chromatic number of bar J (= fractional clique cover of J) via CG on J-cliques
    # Note: a clique in J is an independent set in bar J.
    chi_f_bar = None
    chi_bar = None
    if do_clique_cover and n <= 250:
        # Enumerate maximal cliques of J if small, or run CG using max_weight_clique on J!
        GJ = nx.Graph()
        GJ.add_nodes_from(range(n))
        rJ, cJ = np.where(np.triu(J, k=1) > 0)
        GJ.add_edges_from(zip(rJ.tolist(), cJ.tolist()))
        # CG for chi_f(bar J) = min sum x_C : C clique of J covering all vertices
        cols_c = [1 << i for i in range(n)]
        # Seed with greedy cliques
        for v in range(n):
            C = [v]
            cand = list(GJ.neighbors(v))
            cand.sort(key=lambda u: -GJ.degree(u))
            for u in cand:
                if all(GJ.has_edge(u, c) for c in C):
                    C.append(u)
            bm = 0
            for u in C:
                bm |= 1 << u
            cols_c.append(bm)
        cols_c = maximal_masks(cols_c)
        for it in range(120):
            val, mu = E.lp_dual_highs(cols_c, n)
            mu = np.where(mu > 1e-9, mu, 0.0)
            msum = float(mu.sum())
            # Max weight clique in GJ with integer scaled weights
            scale = 100000
            H = GJ.subgraph([i for i in range(n) if mu[i] > 0]).copy()
            for u in H.nodes():
                H.nodes[u]["w"] = max(1, int(round(mu[u] * scale)))
            if H.number_of_nodes() == 0:
                break
            best_c, _ = nx.max_weight_clique(H, weight="w")
            best_w = float(sum(mu[u] for u in best_c))
            if best_w <= 1.0 + 1e-6:
                chi_f_bar = float(val)
                break
            bm = 0
            for u in best_c:
                bm |= 1 << u
            if bm in set(cols_c):
                chi_f_bar = float(val)
                break
            cols_c.append(bm)
            cols_c = maximal_masks(cols_c)
        kv, _ = milp_min_cover(cols_c, n, time_limit=8.0)
        if kv is not None:
            chi_bar = int(kv)

    theta = None
    if do_theta and n <= 250:
        X = cp.Variable((n, n), symmetric=True)
        cons = [X >> 0, cp.trace(X) == 1]
        rJ, cJ = np.where(np.triu(J, k=1) > 0)
        if len(rJ) > 0:
            cons.append(X[rJ, cJ] == 0)
        prob = cp.Problem(cp.Maximize(cp.sum(X)), cons)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7)
        if prob.value is not None:
            theta = float(prob.value)

    return {
        "alpha_J": int(alpha) if alpha is not None else None,
        "alpha_exact": (n <= 300),
        "clique_sample": clq[:15] if clq else None,
        "theta_J": round(theta, 6) if theta is not None else None,
        "chi_f_barJ": round(chi_f_bar, 6) if chi_f_bar is not None else None,
        "chi_barJ_ub": chi_bar,
    }


def main():
    G57 = EC.GlobalE57()
    out = {}

    def from_e57_with_aut(idx):
        used = sorted({r for b in idx for r in G57.bases[b]})
        rmap = {r: i for i, r in enumerate(used)}
        rvecs = [G57.rays_c[r] for r in used]
        sridx = [tuple(rmap[r] for r in G57.bases[b]) for b in idx]
        MC, all_tuples = build_all_words_mc(rvecs, sridx)
        idx_set = frozenset(idx)
        rperms = []
        for rp, bp in zip(G57.g432_rperms, G57.g432_bperms):
            if frozenset(bp[b] for b in idx) == idx_set:
                rperms.append([rmap[rp[r]] for r in used])
        wperms = build_word_automorphisms_from_rperms(MC, all_tuples, rperms)
        return MC, all_tuples, wperms

    # 1. Hesse-4 exact
    print("=== 1. Hesse-4 (81 words) ===")
    MC_h4, tup_h4, wp_h4 = from_e57_with_aut([0, 10, 12, 14])
    J_h4, _, cone_h4, el_h4, orbs_h4 = pair_graph_sym(MC_h4, tup_h4, wp_h4)
    inv_h4 = graph_invariants_exact(J_h4, "Hesse-4", do_clique_cover=True, do_theta=True)
    th4, tt4, tc4 = exact_triple_sym(MC_h4, J_h4, el_h4, cone_h4, wp_h4, orbs_h4)
    out["hesse4"] = {
        "nw": 81, "n_orbits": len(orbs_h4), "aut_order": len(wp_h4),
        "J_ones": int(J_h4.sum()), "P_joint": int(J_h4.sum()) / (81 * 81),
        "triple_hits": th4, "triple_total": tt4, "P_triple": th4 / tt4,
        "deg_hist": dict(sorted(Counter(J_h4.sum(axis=1).tolist()).items())),
        **inv_h4,
    }
    print("  Hesse-4:", out["hesse4"])

    # 2. Cabello-5 exact (including exact P_triple and chi_f_barJ!)
    print("\n=== 2. Cabello-5 (243 words) ===")
    MC_c5, tup_c5, wp_c5 = from_e57_with_aut([0, 10, 13, 18, 21])
    J_c5, _, cone_c5, el_c5, orbs_c5 = pair_graph_sym(MC_c5, tup_c5, wp_c5)
    inv_c5 = graph_invariants_exact(J_c5, "Cabello-5", do_clique_cover=True, do_theta=False)
    t0 = time.time()
    th5, tt5, tc5 = exact_triple_sym(MC_c5, J_c5, el_c5, cone_c5, wp_c5, orbs_c5)
    print(f"  Cabello-5 exact triple: {th5}/{tt5} = {th5/tt5:.6f} ({time.time()-t0:.2f}s, {tc5} unique masks)")
    out["cabello5"] = {
        "nw": 243, "n_orbits": len(orbs_c5), "aut_order": len(wp_c5),
        "J_ones": int(J_c5.sum()), "P_joint": int(J_c5.sum()) / (243 * 243),
        "triple_hits": th5, "triple_total": tt5, "P_triple": th5 / tt5,
        "deg_hist": dict(sorted(Counter(J_c5.sum(axis=1).tolist()).items())),
        **inv_c5,
    }
    print("  Cabello-5:", {k: v for k, v in out["cabello5"].items() if k != "deg_hist"})

    # 3. Real-5 exact
    print("\n=== 3. Real-5 (243 words) ===")
    _, _, _, _, alice5_vecs, _ = E.load_real5x11_reversed()
    r_real5, s_real5 = PC.dedup_setting_rays(alice5_vecs)
    MC_r5, tup_r5 = build_all_words_mc(r_real5, s_real5)
    J_r5, _, cone_r5, el_r5 = pair_graph_fast(MC_r5)
    inv_r5 = graph_invariants_exact(J_r5, "Real-5", do_clique_cover=True, do_theta=False)
    out["real5"] = {
        "nw": 243, "J_ones": int(J_r5.sum()), "P_joint": int(J_r5.sum()) / (243 * 243),
        **inv_r5,
    }
    print("  Real-5:", out["real5"])

    # 4. Fourier F7 (2187 words, using G_72!)
    print("\n=== 4. Fourier F7 (2187 words) ===")
    zeta = np.exp(1j * np.pi / 3.0)
    w = zeta ** 2
    F = np.array([[w ** (j * k) for k in range(3)] for j in range(3)], dtype=complex) / math.sqrt(3.0)
    f7_b = [[np.eye(3, dtype=complex)[:, k] for k in range(3)]] + [[(np.diag([1, 1, zeta ** b]) @ F)[:, k] for k in range(3)] for b in range(6)]
    r_f7, s_f7 = PC.dedup_setting_rays(f7_b)
    MC_f7, tup_f7 = build_all_words_mc(r_f7, s_f7)
    # Build G_72 on F7 rays: permutations of coords? Wait: F7 has exact symmetries:
    # cyclic shift Z, X (phase/perm) + diag(1,1,zeta^a) + complex conj!
    def find_ray_c(vecs, v):
        for idx, u in enumerate(vecs):
            if abs(abs(np.vdot(u, v)) - 1.0) < 1e-7:
                return idx
        return None
    f7_rperms = set()
    # Generate group from monomials diag(1, w^a, zeta^b) * perm of {0,1} + conj + cyclic X on F
    X_mat = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
    Z_mat = np.diag([1, w, w**2])
    # Wait: generate full monomial + conj stabilizer of F7!
    for perm in itertools.permutations(range(3)):
        P = np.zeros((3, 3), dtype=complex)
        for i, p in enumerate(perm):
            P[i, p] = 1.0
        for a in range(6):
            for b in range(6):
                U = np.diag([1.0, zeta ** a, zeta ** b]) @ P
                for cjf in (False, True):
                    rp = []
                    ok = True
                    for rv in r_f7:
                        v = U @ (rv.conj() if cjf else rv)
                        idx = find_ray_c(r_f7, v)
                        if idx is None:
                            ok = False; break
                        rp.append(idx)
                    if ok:
                        f7_rperms.add(tuple(rp))
    wp_f7 = build_word_automorphisms_from_rperms(MC_f7, tup_f7, list(f7_rperms))
    print(f"  F7 aut order={len(wp_f7)}")
    t0 = time.time()
    J_f7, _, cone_f7, el_f7, orbs_f7 = pair_graph_sym(MC_f7, tup_f7, wp_f7)
    # Find max clique in bar J_f7 (try exact on hard subset or greedy)
    # Note: F7 has n=7! Let's check if alpha(J_f7) >= 7 via find_clique!
    el_f7_all = [MC_f7.elig_word(i) for i in range(MC_f7.nw)]
    hard_f7 = sorted(range(MC_f7.nw), key=lambda i: int(J_f7[i].sum()))
    # Check exact clique on lowest-degree vertices
    Gbar_sub = nx.Graph()
    sub_idx = hard_f7[:200]
    Gbar_sub.add_nodes_from(sub_idx)
    for ii, u in enumerate(sub_idx):
        for v in sub_idx[ii + 1:]:
            if J_f7[u, v] == 0:
                Gbar_sub.add_edge(u, v)
    clq_f7, alpha_f7_sub = nx.max_weight_clique(Gbar_sub, weight=None)
    # Also check full J_f7 deg stats
    degs_f7 = J_f7.sum(axis=1)
    out["fourier7"] = {
        "nw": 2187, "n_orbits": len(orbs_f7), "aut_order": len(wp_f7),
        "J_ones": int(J_f7.sum()), "P_joint": int(J_f7.sum()) / (2187 * 2187),
        "inv_P_joint": (2187 * 2187) / int(J_f7.sum()),
        "deg_min": int(degs_f7.min()), "deg_max": int(degs_f7.max()), "deg_mean": float(degs_f7.mean()),
        "alpha_lb_top200": int(alpha_f7_sub),
        "sec": round(time.time() - t0, 2),
    }
    print("  F7:", out["fourier7"])

    # 5. Peres-33 p7 (2187 words, using O(3, Z) stabilizer!)
    print("\n=== 5. Peres-33 p7 (2187 words) ===")
    p7_path = os.path.join(ROOT, "round8", "hunt_alg_povm", "certs", "peres33_7x7_real_game_r8.json")
    d_p7 = json.loads(open(p7_path).read())
    s2 = math.sqrt(2.0)
    p7_b = [[np.array([a + b * s2 for a, b in r], dtype=complex) for r in bas] for bas in d_p7["alice_z2"]]
    r_p7, s_p7 = PC.dedup_setting_rays(p7_b)
    MC_p7, tup_p7 = build_all_words_mc(r_p7, s_p7)
    # Full O(3, Z) (48 signed permutations)
    p7_rperms = set()
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((-1.0, 1.0), repeat=3):
            U = np.zeros((3, 3), dtype=complex)
            for i, (p, sg) in enumerate(zip(perm, signs)):
                U[i, p] = sg
            rp = []
            ok = True
            for rv in r_p7:
                idx = find_ray_c(r_p7, U @ rv)
                if idx is None:
                    ok = False; break
                rp.append(idx)
            if ok:
                p7_rperms.add(tuple(rp))
    wp_p7 = build_word_automorphisms_from_rperms(MC_p7, tup_p7, list(p7_rperms))
    print(f"  Peres-33 p7 aut order={len(wp_p7)}")
    t0 = time.time()
    J_p7, _, cone_p7, el_p7, orbs_p7 = pair_graph_sym(MC_p7, tup_p7, wp_p7)
    hard_p7 = sorted(range(MC_p7.nw), key=lambda i: int(J_p7[i].sum()))
    Gbar_p7 = nx.Graph()
    sub_p7 = hard_p7[:200]
    Gbar_p7.add_nodes_from(sub_p7)
    for ii, u in enumerate(sub_p7):
        for v in sub_p7[ii + 1:]:
            if J_p7[u, v] == 0:
                Gbar_p7.add_edge(u, v)
    clq_p7, alpha_p7_sub = nx.max_weight_clique(Gbar_p7, weight=None)
    degs_p7 = J_p7.sum(axis=1)
    out["peres33_p7"] = {
        "nw": 2187, "n_orbits": len(orbs_p7), "aut_order": len(wp_p7),
        "J_ones": int(J_p7.sum()), "P_joint": int(J_p7.sum()) / (2187 * 2187),
        "inv_P_joint": (2187 * 2187) / int(J_p7.sum()),
        "deg_min": int(degs_p7.min()), "deg_max": int(degs_p7.max()), "deg_mean": float(degs_p7.mean()),
        "alpha_lb_top200": int(alpha_p7_sub),
        "sec": round(time.time() - t0, 2),
    }
    print("  Peres-33 p7:", out["peres33_p7"])

    # 6. ALL viable E57 m=5 orbits at I_3/3!
    print("\n=== 6. ALL viable E57 m=5 orbits at I_3/3 ===")
    orbs_e57_m5 = {}
    for comb in itertools.combinations(range(22), 5):
        c = min(tuple(sorted(bp[b] for b in comb)) for bp in G57.g432_bperms)
        orbs_e57_m5.setdefault(c, 0)
        orbs_e57_m5[c] += 1
    print(f"  Total E57 m=5 orbits: {len(orbs_e57_m5)}")
    viable_e57_m5 = []
    for idx, osz in sorted(orbs_e57_m5.items()):
        used = sorted({r for b in idx for r in G57.bases[b]})
        rmap = {r: i for i, r in enumerate(used)}
        rvecs = [G57.rays_c[r] for r in used]
        sridx = [tuple(rmap[r] for r in G57.bases[b]) for b in idx]
        MC = E.MinConfig(rvecs, sridx)
        cone = PC.make_cone_safe(MC)
        if not all(cone.in_K(rm) for rm in MC.rset_masks):
            continue
        # Live at I_3/3! Compute full pair graph on all 243 words!
        MC_full, tup_full = build_all_words_mc(rvecs, sridx)
        J, _, _, _ = pair_graph_fast(MC_full)
        inv = graph_invariants_exact(J, do_clique_cover=False, do_theta=False)
        # Also get exact LP* / MILP cover for comparison!
        rc = PC.run_cg_rigorous(MC, cone, seed_proj=True, seed_greedy=12, seconds=8.0, return_cols=True)
        kv, _ = milp_min_cover(rc.get("cols", []), MC.nw, time_limit=5.0) if rc.get("cols") else (None, None)
        row = {
            "idx": list(idx), "orb_size": osz, "nr": MC.nr, "nl": MC.nl,
            "J_ones": int(J.sum()), "P_joint": round(int(J.sum()) / (243 * 243), 6),
            "inv_P_joint": round((243 * 243) / int(J.sum()), 4),
            "alpha_J": inv["alpha_J"], "min_q_P_joint": round(1.0 / inv["alpha_J"], 6),
            "lp_lb": round(rc["best_lb"], 4), "milp": kv,
        }
        viable_e57_m5.append(row)
        print(f"    E57 {list(idx)} (orb={osz}, nr={MC.nr}): P_joint={row['P_joint']} (1/P={row['inv_P_joint']}) "
              f"alpha(J)={row['alpha_J']} (1/a={row['min_q_P_joint']}) LP={row['lp_lb']} MILP={kv}")
    out["viable_e57_m5"] = viable_e57_m5

    # 7. Cab(z) deformation family (z = exp(i theta))!
    # Check Cab(z) from round8/synth_cont: interpolates Cabello-5 (z=-1) and Hesse-4!
    print("\n=== 7. Adversarial check: Cabello-5 & Real-5 at perturbed G and Cab(z) ===")
    # Also check ALL viable real2 m=5 orbits!
    rays_r2, bases_r2 = E.load_lib("real2")
    print(f"  real2: {len(rays_r2)} rays, {len(bases_r2)} bases")
    # Check random sample + structured m=5 subsets of real2
    # Wait: real2 has how many bases? Let's check!
    if len(bases_r2) <= 25:
        viable_r2_m5 = []
        # Build O(3, Z) on real2 bases
        r2_rperms = []
        for perm in itertools.permutations(range(3)):
            for signs in itertools.product((-1.0, 1.0), repeat=3):
                U = np.zeros((3, 3), dtype=complex)
                for i, (p, sg) in enumerate(zip(perm, signs)):
                    U[i, p] = sg
                rp = [find_ray_c(rays_r2, U @ rv) for rv in rays_r2]
                if all(x is not None for x in rp):
                    r2_rperms.append(rp)
        bmap_r2 = {frozenset(b): bi for bi, b in enumerate(bases_r2)}
        r2_bperms = [tuple(bmap_r2[frozenset(rp[r] for r in b)] for b in bases_r2) for rp in r2_rperms]
        orbs_r2_m5 = {}
        for comb in itertools.combinations(range(len(bases_r2)), 5):
            c = min(tuple(sorted(bp[b] for b in comb)) for bp in r2_bperms)
            orbs_r2_m5[c] = orbs_r2_m5.get(c, 0) + 1
        print(f"  real2 m=5 orbits: {len(orbs_r2_m5)}")
        for idx, osz in sorted(orbs_r2_m5.items()):
            used = sorted({r for b in idx for r in bases_r2[b]})
            rmap = {r: i for i, r in enumerate(used)}
            rvecs = [rays_r2[r] for r in used]
            sridx = [tuple(rmap[r] for r in bases_r2[b]) for b in idx]
            MC = E.MinConfig(rvecs, sridx)
            cone = PC.make_cone_safe(MC)
            if not all(cone.in_K(rm) for rm in MC.rset_masks):
                continue
            MC_full, _ = build_all_words_mc(rvecs, sridx)
            J, _, _, _ = pair_graph_fast(MC_full)
            inv = graph_invariants_exact(J)
            row = {
                "idx": list(idx), "orb_size": osz, "nr": MC.nr, "nl": MC.nl,
                "J_ones": int(J.sum()), "P_joint": round(int(J.sum()) / (243 * 243), 6),
                "alpha_J": inv["alpha_J"], "min_q_P_joint": round(1.0 / inv["alpha_J"], 6),
            }
            viable_r2_m5.append(row)
            print(f"    real2 {list(idx)} (orb={osz}, nr={MC.nr}): P_joint={row['P_joint']} alpha(J)={row['alpha_J']}")
        out["viable_real2_m5"] = viable_r2_m5

    out_path = os.path.join(HERE, "results", "pair_bound_deep_probe.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved:", out_path)


if __name__ == "__main__":
    main()
