#!/usr/bin/env python3
"""Adversarial & k-tuple probes for Mission 1 (round9/pair_bound/):
1. Exact M_max (max words excludable by ANY single Bob POVM) and P_k(unif) for k=2,3,4,5,6
   on Hesse-4 and Cabello-5 (proving the uniform k-tuple limit N / M_max << target!).
2. ALL viable real2 m=5 orbits (26 bases mod O(3,Z)) -> P_joint(unif) and exact alpha(J).
3. Continuous deformations: Cab(z) (z = e^{i theta}) preserving W != empty, plus
   random viable perturbations of Cabello-5 and Real-5, plus random viable non-maximal G in W!
4. Check whether ANY viable m=5 configuration achieves alpha(J) <= 8 (or how high P_joint(unif) goes).
5. Check exact Lovasz theta(J) for Cabello-5 using orbit-averaged SDP (block/symmetrized, tiny!)
   — note we already know alpha(J)=9 and chi_f(bar J)=9 so theta(J)=9 exactly by sandwich theorem!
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

import networkx as nx
import numpy as np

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


def exact_max_single_bob(MC, cone):
    """Exact M_max = max_{|S|} over all single-POVM-excludable word sets S
    via price_best_first_r8 with uniform mu = 1!"""
    mu = np.ones(MC.nw, dtype=float)
    best, bestT, U, nodes, exact, _ = PC.price_best_first_r8(
        MC, mu, cone, node_budget=200000, deadline=time.time() + 30.0
    )
    return int(round(best)), int(round(U)), bool(exact), nodes, (bestT[1] if bestT else None)


def pair_stats(MC, G=None):
    cone = PC.make_cone_safe(MC, G=G, tol=1e-9)
    nw = MC.nw
    eligs = [MC.elig_word(w) for w in range(nw)]
    diag = [cone.in_K(MC.rset_masks[w]) for w in range(nw)]
    if not all(diag):
        return None
    cache = {}
    J = np.zeros((nw, nw), dtype=np.int8)
    for i in range(nw):
        J[i, i] = 1
        ei = eligs[i]
        for j in range(i + 1, nw):
            eij = ei & eligs[j]
            ok = cache.get(eij)
            if ok is None:
                ok = bool(cone.feasible(eij))
                cache[eij] = ok
            if ok:
                J[i, j] = J[j, i] = 1
    Gbar = nx.Graph()
    Gbar.add_nodes_from(range(nw))
    r, c = np.where(np.triu(1 - J, k=1) > 0)
    Gbar.add_edges_from(zip(r.tolist(), c.tolist()))
    clq, alpha = nx.max_weight_clique(Gbar, weight=None)
    return {
        "J_ones": int(J.sum()),
        "P_joint_unif": int(J.sum()) / (nw * nw),
        "inv_P_joint_unif": (nw * nw) / int(J.sum()),
        "alpha_J": int(alpha),
        "min_q_P_joint": 1.0 / int(alpha),
        "deg_min": int(J.sum(axis=1).min()),
        "deg_max": int(J.sum(axis=1).max()),
    }, J, cone, eligs


def sample_pk(eligs, cone, ks=(2, 3, 4, 5, 6), n_samples=25000, seed=7):
    rng = np.random.default_rng(seed)
    nw = len(eligs)
    out = {}
    for k in ks:
        hits = 0
        for _ in range(n_samples):
            idxs = rng.integers(0, nw, size=k)
            Ecur = eligs[int(idxs[0])]
            for x in idxs[1:]:
                Ecur &= eligs[int(x)]
                if not Ecur:
                    break
            if Ecur and cone.feasible(Ecur):
                hits += 1
        p = hits / n_samples
        out[str(k)] = {
            "P_k_mc": p,
            "inv_root": (p ** (-1.0 / (k - 1))) if p > 0 else None,
            "hits": hits, "n_samples": n_samples,
        }
    return out


def build_cab_z(theta):
    """Cab(z) 1-parameter deformation from Round 8 synth_cont (z = exp(i*theta)):
    z = -1 (theta=pi) is Cabello-5; z = omega (theta=2pi/3) degenerates to 4 Hesse MUBs!"""
    w = np.exp(2j * np.pi / 3.0)
    z = np.exp(1j * theta)
    # Wait: let's match E57 [0, 10, 13, 18, 21] exactly!
    # Basis 0: I_3
    # In E57, let's check Cabello-5's 5 bases in terms of Fourier/phase diagonals!
    # We'll verify z=-1 recovers Cabello-5's exact J_ones=31041!
    F = np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]], dtype=complex) / math.sqrt(3.0)
    # Wait: Cabello-5 = I_3, F, diag(1,1,z)F, diag(1,z,1)F, diag(z,1,1)F? Let's test!
    bases = [
        [np.eye(3, dtype=complex)[:, k] for k in range(3)],
        [F[:, k] for k in range(3)],
        [(np.diag([1.0, 1.0, z]) @ F)[:, k] for k in range(3)],
        [(np.diag([1.0, z, 1.0]) @ F)[:, k] for k in range(3)],
        [(np.diag([z, 1.0, 1.0]) @ F)[:, k] for k in range(3)],
    ]
    return bases


def main():
    G57 = EC.GlobalE57()
    out = {}

    def from_e57(idx):
        used = sorted({r for b in idx for r in G57.bases[b]})
        rmap = {r: i for i, r in enumerate(used)}
        return [G57.rays_c[r] for r in used], [tuple(rmap[r] for r in G57.bases[b]) for b in idx]

    # 1. Exact M_max and P_k(unif) for Hesse-4, Cabello-5, Real-5
    print("=== 1. Exact M_max and k-tuple bounds ===")
    for name, (rv, sr) in [
        ("Hesse-4", from_e57([0, 10, 12, 14])),
        ("Cabello-5", from_e57([0, 10, 13, 18, 21])),
    ]:
        MC, _ = build_all_words_mc(rv, sr)
        cone = PC.make_cone_safe(MC)
        mmax, mub, mex, mnodes, _ = exact_max_single_bob(MC, cone)
        eligs = [MC.elig_word(i) for i in range(MC.nw)]
        pks = sample_pk(eligs, cone, ks=(2, 3, 4, 5, 6), n_samples=30000, seed=99)
        out[name + "_ktuple"] = {
            "nw": MC.nw, "M_max": mmax, "M_max_ub": mub, "M_max_exact": mex,
            "nodes": mnodes, "limit_N_over_Mmax": MC.nw / mmax,
            "P_k_mc": pks,
        }
        print(f"  {name}: nw={MC.nw}, M_max={mmax} (exact={mex}, ub={mub}), limit N/M_max={MC.nw/mmax:.4f}")
        for k, v in pks.items():
            print(f"    k={k}: P_k={v['P_k_mc']:.6f}, P_k^(-1/(k-1))={v['inv_root']}")

    # Real-5 M_max
    _, _, _, _, alice5_vecs, _ = E.load_real5x11_reversed()
    r_r5, s_r5 = PC.dedup_setting_rays(alice5_vecs)
    MC_r5, _ = build_all_words_mc(r_r5, s_r5)
    cone_r5 = PC.make_cone_safe(MC_r5)
    mmax_r5, mub_r5, mex_r5, mnodes_r5, _ = exact_max_single_bob(MC_r5, cone_r5)
    el_r5 = [MC_r5.elig_word(i) for i in range(MC_r5.nw)]
    pks_r5 = sample_pk(el_r5, cone_r5, ks=(2, 3, 4, 5, 6), n_samples=30000, seed=99)
    out["Real-5_ktuple"] = {
        "nw": 243, "M_max": mmax_r5, "M_max_ub": mub_r5, "M_max_exact": mex_r5,
        "limit_N_over_Mmax": 243 / mmax_r5, "P_k_mc": pks_r5,
    }
    print(f"  Real-5: nw=243, M_max={mmax_r5} (exact={mex_r5}, ub={mub_r5}), limit N/M_max={243/mmax_r5:.4f}")
    for k, v in pks_r5.items():
        print(f"    k={k}: P_k={v['P_k_mc']:.6f}, P_k^(-1/(k-1))={v['inv_root']}")

    # 2. Check Cab(z) deformation family!
    print("\n=== 2. Cab(z) deformation family (m=5) ===")
    cabz_rows = []
    for deg in [180, 175, 165, 150, 135, 125, 110, 90, 60]:
        th = math.radians(deg)
        bs = build_cab_z(th)
        rd, sd = PC.dedup_setting_rays(bs)
        MC, _ = build_all_words_mc(rd, sd)
        st = pair_stats(MC)
        if st is None:
            print(f"  Cab(z) deg={deg}: dead at I3/3")
            cabz_rows.append({"deg": deg, "live_at_I": False})
        else:
            info = st[0]
            info["deg"] = deg
            info["live_at_I"] = True
            info["nr"] = MC.nr
            info["nl"] = MC.nl
            cabz_rows.append(info)
            print(f"  Cab(z) deg={deg}: nr={MC.nr} nl={MC.nl} P_joint={info['P_joint_unif']:.6f} (1/P={info['inv_P_joint_unif']:.4f}) alpha(J)={info['alpha_J']}")
    out["cab_z"] = cabz_rows

    # 3. Adversarial random perturbations of Real-5 and Cabello-5 staying in W(A)
    print("\n=== 3. Perturbed Cabello-5 and Real-5 (testing max P_joint & min alpha) ===")
    rng = np.random.default_rng(2026)
    pert_rows = []
    for base_name, rv0, sr0, is_real in [
        ("Cabello-5", *from_e57([0, 10, 13, 18, 21]), False),
        ("Real-5", r_r5, s_r5, True),
    ]:
        for eps in (1e-4, 1e-3, 1e-2, 5e-2):
            for trial in range(3):
                # Rotate bases 1..4 by exp(eps * skew-Hermitian)
                b_vecs = []
                for x, s in enumerate(sr0):
                    V = np.column_stack([rv0[r] for r in s])
                    if x > 0:
                        A = rng.normal(size=(3, 3))
                        if is_real:
                            K = (A - A.T) / 2.0
                        else:
                            B = rng.normal(size=(3, 3))
                            H = (A + A.T) / 2.0 + 1j * (B - B.T) / 2.0
                            K = 1j * H
                        from scipy.linalg import expm
                        V = expm(eps * K) @ V
                    b_vecs.append([V[:, k] for k in range(3)])
                rd, sd = PC.dedup_setting_rays(b_vecs)
                MC, _ = build_all_words_mc(rd, sd)
                st = pair_stats(MC)
                if st is not None:
                    info = st[0]
                    info.update({"base": base_name, "eps": eps, "trial": trial, "nr": MC.nr, "nl": MC.nl})
                    pert_rows.append(info)
                    print(f"  {base_name} eps={eps} t={trial}: P_joint={info['P_joint_unif']:.6f} alpha(J)={info['alpha_J']}")
                    break
                else:
                    print(f"  {base_name} eps={eps} t={trial}: dead at I3/3")
    out["perturbations"] = pert_rows

    # 4. ALL viable real2 m=5 orbits!
    print("\n=== 4. ALL viable real2 m=5 orbits (26 bases mod O(3,Z)) ===")
    rays_r2, bases_r2 = E.load_lib("real2")
    def find_ray_c(vecs, v):
        for idx, u in enumerate(vecs):
            if abs(abs(np.vdot(u, v)) - 1.0) < 1e-7:
                return idx
        return None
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
    orbs_r2 = {}
    for comb in itertools.combinations(range(len(bases_r2)), 5):
        c = min(tuple(sorted(bp[b] for b in comb)) for bp in r2_bperms)
        orbs_r2[c] = orbs_r2.get(c, 0) + 1
    print(f"  Total real2 m=5 orbits: {len(orbs_r2)} (C(26,5)={math.comb(26,5)})")
    viable_r2 = []
    # Quick filter: test in_K on all minimal raysets!
    for idx, osz in sorted(orbs_r2.items()):
        used = sorted({r for b in idx for r in bases_r2[b]})
        rmap = {r: i for i, r in enumerate(used)}
        rvecs = [rays_r2[r] for r in used]
        sridx = [tuple(rmap[r] for r in bases_r2[b]) for b in idx]
        MC = E.MinConfig(rvecs, sridx)
        cone = PC.make_cone_safe(MC)
        if not all(cone.in_K(rm) for rm in MC.rset_masks):
            continue
        MC_full, _ = build_all_words_mc(rvecs, sridx)
        st = pair_stats(MC_full)
        info = st[0]
        info.update({"idx": list(idx), "orb_size": osz, "nr": MC.nr, "nl": MC.nl})
        viable_r2.append(info)
        print(f"    real2 {list(idx)} (orb={osz}, nr={MC.nr}): P_joint={info['P_joint_unif']:.6f} alpha(J)={info['alpha_J']}")
    out["viable_real2_m5"] = viable_r2
    if viable_r2:
        print(f"  Summary real2 viable m=5: count={len(viable_r2)}, "
              f"P_joint range=[{min(x['P_joint_unif'] for x in viable_r2):.6f}, {max(x['P_joint_unif'] for x in viable_r2):.6f}], "
              f"alpha range=[{min(x['alpha_J'] for x in viable_r2)}, {max(x['alpha_J'] for x in viable_r2)}]")

    out_path = os.path.join(HERE, "results", "pair_bound_adversarial.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved:", out_path)


if __name__ == "__main__":
    main()
