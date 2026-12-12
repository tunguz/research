#!/usr/bin/env python3
"""Step 1 (CHEAP KILL TEST) for Mission 1 (round9/pair_bound/).

Computes the exact joint-excludability graph J(A, G) and its invariants:
  - P_joint(uniform) = |J| / N^2  (equals Born P_joint for ONBs at G = I_3/3)
  - P_joint(Born) for general G
  - exact alpha(J) = omega(bar J) = 1 / min_{q in Delta} P_joint(A, G; q)
  - Lovasz theta(J) (via Clarabel SDP)
  - fractional clique cover bar_chi_f(J) = chi_f(bar J) (if small)
  - P_triple(uniform) (exact or Monte Carlo + exact check)
for Cabello-5, Hesse-4, Real-5, Fourier-7, Peres-33 p7, and Haar random 4- and 5-basis configs.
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

import clarabel
import numpy as np
import scipy.sparse as sp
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
import povm_core_r8 as PC


def build_all_words_mc(distinct_vecs, settings_ridx, tol=1e-9):
    """Build MinConfig with ALL prod(|S_x|) raw words (NOT collapsed to minimal raysets,
    though we also track minimal rayset map for fast cone queries!)."""
    all_tuples = list(itertools.product(*settings_ridx))
    rset_masks = []
    for tup in all_tuples:
        bm = 0
        for r in tup:
            bm |= 1 << r
        rset_masks.append(bm)
    MC = E.MinConfig(distinct_vecs, settings_ridx, rset_masks=rset_masks, is_complete=True, tol=tol)
    return MC, all_tuples


def compute_pair_graph(MC, G=None, force_complex=False):
    """Compute exact N x N joint-excludability matrix J (1 iff G in C({w, w'}))
    using deduplicated eligible-generator bitmasks E(w) & E(w') for speed."""
    cone = PC.make_cone_safe(MC, G=G, tol=1e-9, force_complex=force_complex)
    nw = MC.nw
    eligs = [MC.elig_word(w) for w in range(nw)]

    # First check diagonal (single-word feasibility G in K(w))
    diag_ok = [cone.in_K(MC.rset_masks[w]) for w in range(nw)]
    n_dead = sum(1 for x in diag_ok if not x)

    # Deduplicate pair generator masks
    pair_E_cache = {}
    J = np.zeros((nw, nw), dtype=np.int8)
    for i in range(nw):
        if diag_ok[i]:
            J[i, i] = 1
        ei = eligs[i]
        for j in range(i + 1, nw):
            if not (diag_ok[i] and diag_ok[j]):
                continue
            Eij = ei & eligs[j]
            ok = pair_E_cache.get(Eij)
            if ok is None:
                ok = bool(cone.feasible(Eij))
                pair_E_cache[Eij] = ok
            if ok:
                J[i, j] = 1
                J[j, i] = 1
    return J, diag_ok, cone.nsolve, len(pair_E_cache), eligs, cone


def max_clique_barJ(J, max_nodes_exact=400):
    """Exact max independent set alpha(J) = omega(bar J) via networkx."""
    n = J.shape[0]
    Gbar = nx.Graph()
    Gbar.add_nodes_from(range(n))
    rows, cols = np.where(np.triu(1 - J, k=1) > 0)
    Gbar.add_edges_from(zip(rows.tolist(), cols.tolist()))
    # Note: if J[i,i]==0 (word not in W), exclude it from valid vertices
    valid = [i for i in range(n) if J[i, i] == 1]
    if len(valid) < n:
        Gbar = Gbar.subgraph(valid).copy()
    if len(valid) <= max_nodes_exact:
        clq, sz = nx.max_weight_clique(Gbar, weight=None)
        return int(sz), sorted(clq), True
    return None, None, False


def lovasz_theta(J):
    """Compute Lovasz theta(J) via Clarabel SDP:
      max Tr(J_all X)  s.t. Tr(X) = 1, X_ij = 0 for all (i,j) in E(J) (i != j), X >= 0.
    Wait: check definition!
      For independent set S of J (size k): X = (1/k) 1_S 1_S^T has Tr(X)=1, X_ij=0 for i!=j in E(J),
      Tr(J_all X) = k. So alpha(J) <= theta(J) <= bar_chi_f(J) <= bar_chi(J) <= n_POVM!
    """
    n = J.shape[0]
    # Variables: upper triangle of symmetric n x n X (n*(n+1)//2 vars)
    # Wait: only feasible for n <= 250; for n=81 (3321 vars) or n=243 (29646 vars)
    if n > 100:
        return None
    # Use cvxpy or Clarabel directly
    import cvxpy as cp
    X = cp.Variable((n, n), symmetric=True)
    cons = [X >> 0, cp.trace(X) == 1]
    rows, cols = np.where(np.triu(J, k=1) > 0)
    if len(rows) > 0:
        cons.append(X[rows, cols] == 0)
    prob = cp.Problem(cp.Maximize(cp.sum(X)), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    return float(prob.value)


def sample_triple_prob(eligs, cone, n_samples=10000, seed=42):
    """Estimate P_triple(uniform) = Pr_{w1,w2,w3}[G in C({w1,w2,w3})]."""
    rng = np.random.default_rng(seed)
    nw = len(eligs)
    hits = 0
    for _ in range(n_samples):
        i, j, k = rng.integers(0, nw, size=3)
        E3 = eligs[int(i)] & eligs[int(j)] & eligs[int(k)]
        if E3 and cone.feasible(E3):
            hits += 1
    return hits / n_samples


def exact_triple_prob(eligs, cone):
    """Exact P_triple(uniform) for small nw (e.g., Hesse-4 nw=81 -> 81^3 = 531,441 triples)."""
    nw = len(eligs)
    # Use symmetry over ordered triples (i,j,k)
    total_hits = 0
    cache = {}
    for i in range(nw):
        ei = eligs[i]
        # (i, i, i): 1
        if cone.feasible(ei):
            total_hits += 1
        for j in range(i + 1, nw):
            eij = ei & eligs[j]
            ok2 = cache.get(eij)
            if ok2 is None:
                ok2 = bool(cone.feasible(eij))
                cache[eij] = ok2
            if not ok2:
                continue
            # (i,i,j), (i,j,i), (j,i,i) and (i,j,j),(j,i,j),(j,j,i) -> 6 triples
            total_hits += 6
            for k in range(j + 1, nw):
                eijk = eij & eligs[k]
                if not eijk:
                    continue
                ok3 = cache.get(eijk)
                if ok3 is None:
                    ok3 = bool(cone.feasible(eijk))
                    cache[eijk] = ok3
                if ok3:
                    total_hits += 6
    return total_hits, nw ** 3


def analyze_config(name, distinct_vecs, settings_ridx, n_known, G=None, do_exact_triple=False, do_theta=False):
    t0 = time.time()
    MC, all_tuples = build_all_words_mc(distinct_vecs, settings_ridx)
    J, diag_ok, nsolve, nuniqE, eligs, cone = compute_pair_graph(MC, G=G)
    nw = MC.nw
    n_dead = sum(1 for x in diag_ok if not x)
    ones = int(J.sum())
    p_unif = ones / (nw * nw)

    # Born weights: for ONBs at G, p(w) = prod_x <a_{x, w_x} | G | a_{x, w_x}>
    G_use = (np.eye(3, dtype=complex) / 3.0) if G is None else np.asarray(G, dtype=complex)
    ray_p = [float(np.real(v.conj() @ G_use @ v)) for v in MC.distinct]
    q_born = np.array([math.prod(ray_p[r] for r in tup) for tup in all_tuples], dtype=float)
    q_born /= q_born.sum()
    p_born = float(q_born @ J @ q_born)

    # Degree distribution in J
    degs = J.sum(axis=1)
    deg_min, deg_max, deg_mean = int(degs.min()), int(degs.max()), float(degs.mean())

    # Exact alpha(J) = omega(bar J)
    alpha, clq, alpha_exact = max_clique_barJ(J, max_nodes_exact=300)
    theta = lovasz_theta(J) if do_theta else None

    if do_exact_triple and nw <= 100:
        t_hits, t_tot = exact_triple_prob(eligs, cone)
        p_triple = t_hits / t_tot
        triple_exact = True
    else:
        p_triple = sample_triple_prob(eligs, cone, n_samples=20000, seed=42)
        t_hits, t_tot = None, nw ** 3
        triple_exact = False

    rec = {
        "name": name,
        "m": MC.m, "nr": MC.nr, "nl": MC.nl, "nw": nw,
        "n_known": n_known, "target_1_over_n": round(1.0 / n_known, 6) if n_known else None,
        "n_dead_words": n_dead,
        "J_ones": ones, "J_total": nw * nw,
        "P_joint_unif": p_unif,
        "inv_P_joint_unif": (1.0 / p_unif) if p_unif > 0 else None,
        "P_joint_born": p_born,
        "inv_P_joint_born": (1.0 / p_born) if p_born > 0 else None,
        "deg_min": deg_min, "deg_max": deg_max, "deg_mean": round(deg_mean, 4),
        "alpha_J": alpha, "alpha_exact": alpha_exact,
        "min_q_P_joint": (1.0 / alpha) if alpha else None,
        "lovasz_theta": round(theta, 6) if theta is not None else None,
        "P_triple": p_triple, "triple_exact": triple_exact,
        "triple_hits": t_hits, "triple_total": t_tot,
        "inv_sqrt_P_triple": (1.0 / math.sqrt(p_triple)) if p_triple > 0 else None,
        "nsolve": nsolve, "nuniqE": nuniqE,
        "sec": round(time.time() - t0, 3),
    }
    print(f"[{name}] m={MC.m} nw={nw} dead={n_dead} | "
          f"P_unif={p_unif:.6f} (1/P={rec['inv_P_joint_unif']:.4f}) | "
          f"P_born={p_born:.6f} (1/P={rec['inv_P_joint_born']:.4f}) | "
          f"deg=[{deg_min},{deg_max}] mean={deg_mean:.2f} | "
          f"alpha(J)={alpha} (1/alpha={rec['min_q_P_joint'] if alpha else None}) | "
          f"theta={rec['lovasz_theta']} | "
          f"P_triple={p_triple:.6f} (1/sqrt(P3)={rec['inv_sqrt_P_triple']:.4f}) | "
          f"n_known={n_known} (1/n={rec['target_1_over_n']}) | {rec['sec']}s")
    return rec, J


def main():
    rays_e57, bases_e57 = E.load_lib("e57")
    results = []

    # 1. Four Hesse MUBs: E57 [0, 10, 12, 14]
    def from_e57(idx):
        used = sorted({r for b in idx for r in bases_e57[b]})
        rmap = {r: i for i, r in enumerate(used)}
        return [rays_e57[r] for r in used], [tuple(rmap[r] for r in bases_e57[b]) for b in idx]

    r_hesse, s_hesse = from_e57([0, 10, 12, 14])
    rec, _ = analyze_config("Hesse-4 (I3/3)", r_hesse, s_hesse, n_known=12, do_exact_triple=True, do_theta=True)
    results.append(rec)

    # 2. Cabello's 5 bases: E57 [0, 10, 13, 18, 21]
    r_cab5, s_cab5 = from_e57([0, 10, 13, 18, 21])
    rec, J_cab5 = analyze_config("Cabello-5 (I3/3)", r_cab5, s_cab5, n_known=9, do_exact_triple=False, do_theta=False)
    results.append(rec)

    # 3. Real analogue 5 bases
    _, _, _, _, alice5_vecs, _ = E.load_real5x11_reversed()
    r_real5, s_real5 = PC.dedup_setting_rays(alice5_vecs)
    rec, _ = analyze_config("Real-5 (I3/3)", r_real5, s_real5, n_known=11, do_exact_triple=False, do_theta=False)
    results.append(rec)

    # 4. Cabello-5 at a non-maximal G in W(Cabello-5)
    MC_cab5 = E.MinConfig(r_cab5, s_cab5)
    wst, gs = PC.sample_extreme_W(MC_cab5, n_dirs=3, seed=7)
    if gs:
        rec, _ = analyze_config("Cabello-5 (extreme G in W)", r_cab5, s_cab5, n_known=9, G=gs[0])
        results.append(rec)

    # 5. Random Haar complex and real 4- and 5-basis configs
    rng = np.random.default_rng(123)
    def haar_unitary(real=False):
        Z = rng.normal(size=(3, 3)) + (0 if real else 1j * rng.normal(size=(3, 3)))
        Q, R = np.linalg.qr(Z)
        d = np.diag(R)
        Q = Q * (d / np.abs(d))[None, :]
        return [Q[:, k] for k in range(3)]

    for kind, is_real in [("Haar-C", False), ("Haar-R", True)]:
        for m in (4, 5):
            # Take first basis = I_3, rest random
            bsets = [[np.eye(3)[k].astype(complex) for k in range(3)]] + [haar_unitary(real=is_real) for _ in range(m - 1)]
            rd, sd = PC.dedup_setting_rays(bsets)
            rec, _ = analyze_config(f"{kind}-{m} (I3/3)", rd, sd, n_known=None)
            results.append(rec)

    out_path = os.path.join(HERE, "results", "kill_test_prelim.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print("Saved:", out_path)


if __name__ == "__main__":
    main()
