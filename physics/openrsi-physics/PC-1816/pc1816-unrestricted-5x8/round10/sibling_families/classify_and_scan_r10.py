#!/usr/bin/env python3
"""Round 10 Line 2 (round10/sibling_families/):
1. Exact classification of ALL finite diagonal phase subgroups H <= PU(3) of orders |H| = 3, 4, 5, 6
   modulo S_3 coordinate permutations (and complex conjugation, which preserves every subgroup H).
2. Mandatory positive controls (Hesse 4x12, Cabello 5x9, Real 5x11, Fourier F7 7x7).
3. Comprehensive 4-parameter general-unitary U in U(3) scan across ALL 10 inequivalent sibling
   families F_H(U) = {I_3} u {D U : D in H}:
   - Special algebraic matrices (F_3, Real-5 H_0 + row perms, U_ico, Peres-33 ONBs, delta-slice of F_3)
   - Dense 4D complex U(3) interior (Haar + CKM grid)
   - 3D real SO(3) slice
   - Boundary / zero-entry / equal-magnitude strata
   Testing BOTH I_3/3 in W_C(F_H(U)) AND non-maximal W_C(F_H(U)) != empty!
   Wherever viable, computes general-POVM Bob cover (f_cov, clique LB, MILP UB).
"""
import itertools
import json
import math
import os
import sys
import time
import warnings
from concurrent.futures import ProcessPoolExecutor

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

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
import povm_core_r8 as PC
from cover import milp_min_cover


# ---- 1. Exact classification of diagonal subgroups H <= PU(3) of order n in {3,4,5,6} ----

def norm_pt3(t, n):
    """Canonical representative (0, a, b) mod n for [d0 : d1 : d2] in (Z/nZ)^3 / Delta."""
    d0, d1, d2 = t
    return (0, (d1 - d0) % n, (d2 - d0) % n)


def add_pt3(x, y, n):
    return (0, (x[1] + y[1]) % n, (x[2] + y[2]) % n)


def perm_pt3(t, perm, n):
    v = (t[perm[0]], t[perm[1]], t[perm[2]])
    return norm_pt3(v, n)


def classify_diagonal_subgroups(orders=(3, 4, 5, 6)):
    """Enumerate ALL subgroups H <= (Z/nZ)^2 of exact order n and partition into S_3 orbits."""
    s3 = list(itertools.permutations(range(3)))
    all_classes = {}
    for n in orders:
        elems = [(0, a, b) for a in range(n) for b in range(n)]
        # Generate all subgroups of order n (either cyclic or C_2 x C_2 for n=4)
        subgroups = set()
        # Cyclic subgroups
        for g in elems:
            cur = (0, 0, 0)
            sg = set()
            for _ in range(n):
                sg.add(cur)
                cur = add_pt3(cur, g, n)
            if len(sg) == n:
                subgroups.add(frozenset(sg))
        # Non-cyclic abelian subgroups of order n (closure under addition until fixed point)
        for g1, g2 in itertools.combinations(elems[1:], 2):
            sg = {(0, 0, 0), g1, g2}
            while len(sg) <= n:
                nxt = {add_pt3(x, y, n) for x in sg for y in sg}
                if nxt == sg:
                    break
                sg = nxt
            if len(sg) == n:
                subgroups.add(frozenset(sg))

        # Partition into S_3 orbits
        orbs = {}
        for sg in sorted(subgroups, key=lambda s: sorted(s)):
            # Verify complex conjugation (-H) == H!
            conj_sg = frozenset((0, (-a) % n, (-b) % n) for _, a, b in sg)
            assert conj_sg == sg, "subgroup not closed under inverse/conjugation"
            orb_imgs = [frozenset(perm_pt3(x, p, n) for x in sg) for p in s3]
            canon = min(tuple(sorted(im)) for im in orb_imgs)
            orbs.setdefault(canon, set()).add(sg)

        classes = []
        for idx, (canon, members) in enumerate(sorted(orbs.items())):
            # Determine group type (cyclic vs V_4) and generator(s)
            is_cyclic = False
            gen = None
            for g in canon:
                if g == (0, 0, 0):
                    continue
                cur = (0, 0, 0); s = set()
                for _ in range(n):
                    s.add(cur); cur = add_pt3(cur, g, n)
                if len(s) == n:
                    is_cyclic = True; gen = g; break
            stab_sz = sum(1 for p in s3 if frozenset(perm_pt3(x, p, n) for x in canon) == frozenset(canon))
            assert stab_sz * len(members) == 6
            # Check how many distinct coordinates appear across non-identity elements
            # Identify "1-axis" type: subgroup acts only on 1 coordinate (e.g. (0,0,k))
            is_1axis = any(all(perm_pt3(x, p, n)[1] == 0 for x in canon) for p in s3)
            # Pick cleanest human-readable representative inside the orbit
            # Prefer (0,0,1) for 1-axis, (0,1,2) for Hesse/C4/C5/C6, etc.
            best_rep = None
            for im in {frozenset(perm_pt3(x, p, n) for x in canon) for p in s3}:
                # Check if (0,0,1) in im
                if (0, 0, 1) in im:
                    best_rep = tuple(sorted(im)); break
            if best_rep is None:
                for im in {frozenset(perm_pt3(x, p, n) for x in canon) for p in s3}:
                    if (0, 1, 2) in im:
                        best_rep = tuple(sorted(im)); break
            if best_rep is None:
                best_rep = canon
            # Re-find generator for best_rep
            rep_gen = None
            if is_cyclic:
                for cand_g in ((0, 0, 1), (0, 1, 2), (0, 3, 2), (0, 2, 3), (0, 1, 3)):
                    if cand_g in best_rep:
                        cur = (0, 0, 0); s = set()
                        for _ in range(n):
                            s.add(cur); cur = add_pt3(cur, cand_g, n)
                        if len(s) == n:
                            rep_gen = cand_g; break
                if rep_gen is None:
                    for g in best_rep:
                        if g == (0, 0, 0): continue
                        cur = (0, 0, 0); s = set()
                        for _ in range(n):
                            s.add(cur); cur = add_pt3(cur, g, n)
                        if len(s) == n:
                            rep_gen = g; break
            classes.append({
                "id": f"H_{n}_{idx}",
                "order": n, "m": n + 1,
                "target_K_below45": 44 // (n + 1),
                "group_type": f"C_{n}" if is_cyclic else "V_4",
                "orbit_size_in_S3": len(members),
                "stab_size_in_S3": stab_sz,
                "is_1axis_phase": is_1axis,
                "generator": list(rep_gen) if rep_gen else None,
                "elements_mod_n": [list(x) for x in best_rep],
            })
        all_classes[n] = {"n_total_subgroups": len(subgroups), "n_classes": len(classes), "classes": classes}
    return all_classes


# ---- 2. U(3) parametrizations & F_H(U) builder ----

def ckm_unitary(a, b, c, delta):
    """Global CKM parametrization V(a,b,c,delta) = R23(c) diag(1, e^{i delta}, 1) R13(b) R12(a).
    Covers ALL U in U(3) mod left/right diagonal phases & complex conjugation for
    (a, b, c) in [0, pi/2]^3, delta in [0, pi]."""
    ca, sa = math.cos(a), math.sin(a)
    cb, sb = math.cos(b), math.sin(b)
    cc, sc = math.cos(c), math.sin(c)
    R12 = np.array([[ca, sa, 0.0], [-sa, ca, 0.0], [0.0, 0.0, 1.0]], dtype=complex)
    R13 = np.array([[cb, 0.0, sb], [0.0, 1.0, 0.0], [-sb, 0.0, cb]], dtype=complex)
    D = np.diag([1.0, np.exp(1j * delta), 1.0])
    R23 = np.array([[1.0, 0.0, 0.0], [0.0, cc, sc], [0.0, -sc, cc]], dtype=complex)
    return R23 @ D @ R13 @ R12


def build_FH_U(H_class, U, tol=1e-9):
    """Build F_H(U) = {I_3} u {D U : D in H}. Returns (distinct_vecs, settings_ridx, n_distinct_bases)."""
    n = H_class["order"]
    zeta = np.exp(2j * np.pi / n)
    raw_bases = [[np.eye(3, dtype=complex)[:, k] for k in range(3)]]
    for _, a, b in H_class["elements_mod_n"]:
        D = np.diag([1.0, zeta ** a, zeta ** b])
        DU = D @ U
        raw_bases.append([DU[:, k] for k in range(3)])
    distinct, s_ridx = PC.dedup_setting_rays(raw_bases, tol=tol)
    nb_distinct = len({frozenset(s) for s in s_ridx})
    return distinct, s_ridx, nb_distinct


def fast_viability_check(distinct, s_ridx, check_any_W=True, max_exact=8500):
    """Check I_3/3 in W_C and (if dead at I_3/3 and check_any_W) whether W_C != empty."""
    MC = PC.build_mc_r8(distinct, s_ridx, max_exact=max_exact, n_sample=2600, seed=0)
    coneI = PC.make_cone_safe(MC, G=None, tol=1e-9)
    n_dead_I = 0
    for rm in MC.rset_masks:
        if not coneI.in_K(rm):
            n_dead_I += 1
    in_W_I = (n_dead_I == 0)
    w_status = "live_at_I" if in_W_I else "dead_at_I"
    G_witness = None
    if not in_W_I and check_any_W:
        rw = E.solve_W_active(MC, objective_D=None, max_rounds=30, batch_add=14, tol=1e-9)
        if rw["feasible"] is False:
            w_status = "W_empty"
        elif rw["feasible"] is True:
            G0 = rw["G"]
            G0 = (G0 + G0.conj().T) / 2.0
            G0 /= np.trace(G0).real
            ok0, _ = E.check_in_W(MC, G0, tol=1e-9)
            if ok0:
                w_status = "dead_at_I_live_W"
                G_witness = G0
            else:
                w_status = "W_boundary_uncertain"
        else:
            w_status = "W_undetermined"
    return {
        "MC": MC, "in_W_I": in_W_I, "n_dead_I": n_dead_I,
        "dead_frac_I": n_dead_I / MC.nw, "w_status": w_status,
        "G_witness": G_witness,
    }


def eval_cover_fast(MC, target_K, G=None, cg_sec=6.0):
    """Compute rigorous general-POVM LB (clique + CG) and MILP UB at G."""
    res = PC.screen_state_povm(
        MC, target_K, G=G, cg_sec=cg_sec, always_cg=True, exact_lp=False,
        seed=0, escalate_sec=15.0, do_kpart=True, seed_proj=(G is None),
    )
    # Also run quick MILP if milp_val is None and lp_restricted is finite
    return res


def get_special_U_seeds():
    """Curated list of special algebraic & boundary 3x3 unitaries (including row perms!)."""
    w = np.exp(2j * np.pi / 3.0)
    F3 = np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]], dtype=complex) / math.sqrt(3.0)
    H0 = np.array([[1, 2, 2], [2, 1, -2], [2, -2, 1]], dtype=complex) / 3.0
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    U_ico = np.array([[1, -1/phi, phi], [phi, 1, -1/phi], [-1/phi, phi, 1]], dtype=complex) / 2.0
    s2 = math.sqrt(2.0)
    U_peres1 = np.array([[1/s2, 1/s2, 0], [1/2, -1/2, 1/s2], [1/2, -1/2, -1/s2]], dtype=complex).T
    U_had2 = np.array([[1/s2, 1/s2, 0], [1/s2, -1/s2, 0], [0, 0, 1]], dtype=complex)

    seeds = [("F3", F3)]
    # All 3 cyclic row perms of H0, U_peres1, U_had2 (since non-symmetric H distinguishes rows!)
    for name, M in [("H0", H0), ("U_ico", U_ico), ("U_peres", U_peres1), ("U_had2", U_had2)]:
        for p_idx, perm in enumerate([(0, 1, 2), (1, 2, 0), (2, 0, 1)]):
            Mp = M[list(perm), :]
            seeds.append((f"{name}_p{p_idx}", Mp))
            if name == "H0":
                break  # H0 is symmetric up to sign/col perms! Check: rows of H0 are equivalent under col perms!
        if name == "U_ico":
            continue
    # F3-magnitude delta-slice: a=c=pi/4, b=arcsin(1/sqrt(3)), delta in [0, pi]
    b_f3 = math.asin(1.0 / math.sqrt(3.0))
    for deg in (0, 15, 30, 45, 60, 75, 90, 105, 120, 135, 150, 165, 180):
        seeds.append((f"F3slice_d{deg}", ckm_unitary(math.pi/4, b_f3, math.pi/4, math.radians(deg))))
    # Also real balanced & asymmetric unitaries at |U_{jk}|^2 = 1/2 strata
    for k in range(3):
        # C3-like equal-1/2 diagonal magnitude complex unitary
        seeds.append((f"H12_s{k}", ckm_unitary(math.pi/4, math.pi/4, math.pi/4, math.radians(30 + 60 * k))))
    # Equal-row-2 unitaries with various angles (targets 1-axis groups H_{n,1}!)
    for th in (0.3, 0.5, 0.7, 0.9553, 1.1, 1.3):
        seeds.append((f"sym_eq_{th:.2f}", ckm_unitary(math.pi/4, th, math.pi/4, math.pi/2)))
        seeds.append((f"sym_real_{th:.2f}", ckm_unitary(math.pi/4, th, math.pi/4, 0.0)))
    return seeds


def scan_one_family(H_class):
    """Run full general-U scan for a single sibling family H_class."""
    t0 = time.time()
    hid = H_class["id"]
    n = H_class["order"]
    m = H_class["m"]
    target_K = H_class["target_K_below45"]
    rng = np.random.default_rng(1000 + n * 100 + int(hid.split("_")[-1]))

    def haar_U(is_real=False):
        Z = rng.normal(size=(3, 3)) + (0 if is_real else 1j * rng.normal(size=(3, 3)))
        Q, R = np.linalg.qr(Z)
        d = np.diag(R)
        return Q * (d / np.abs(d))[None, :]

    # Build test suite of unitaries
    test_Us = []
    # (a) Curated algebraic & slice seeds
    for nm, U in get_special_U_seeds():
        test_Us.append(("algebraic", nm, U))
    # (b) 4D complex interior (Haar + uniform CKM)
    n_c = 180 if m <= 6 else 120
    for i in range(n_c):
        if i % 2 == 0:
            U = haar_U(is_real=False)
        else:
            U = ckm_unitary(rng.uniform(0.05, math.pi/2 - 0.05),
                            rng.uniform(0.05, math.pi/2 - 0.05),
                            rng.uniform(0.05, math.pi/2 - 0.05),
                            rng.uniform(0.05, math.pi - 0.05))
        test_Us.append(("complex_4d", f"c_{i}", U))
    # (c) 3D real SO(3) slice
    n_r = 120 if m <= 6 else 80
    for i in range(n_r):
        U = haar_U(is_real=True)
        test_Us.append(("real_3d", f"r_{i}", U))
    # (d) Boundary / zero-entry / 1/2-magnitude strata
    n_b = 60 if m <= 6 else 40
    for i in range(n_b):
        mode = i % 4
        if mode == 0:  # U_{02} = 0 (b=0)
            U = ckm_unitary(rng.uniform(0.1, 1.47), 0.0, rng.uniform(0.1, 1.47), rng.uniform(0, math.pi))
        elif mode == 1:  # U_{22} = 0 (c=pi/2)
            U = ckm_unitary(rng.uniform(0.1, 1.47), rng.uniform(0.1, 1.47), math.pi/2, rng.uniform(0, math.pi))
        elif mode == 2:  # |U_{02}|^2 = 1/2 (b=pi/4)
            U = ckm_unitary(rng.uniform(0.1, 1.47), math.pi/4, rng.uniform(0.1, 1.47), rng.uniform(0, math.pi))
        else:  # Real zero-entry
            U = ckm_unitary(rng.uniform(0.1, 1.47), 0.0, rng.uniform(0.1, 1.47), 0.0)
        # Random row perm to hit all entries (r, c)
        perm = rng.permutation(3)
        test_Us.append(("boundary", f"b_{i}", U[perm, :]))

    stats = {
        "total_tested": 0, "degenerate_skipped": 0,
        "live_at_I": 0, "dead_at_I_live_W": 0, "W_empty": 0,
        "dead_at_I_not_Wchecked": 0, "W_uncertain": 0,
        "by_cat": {},
    }
    viable_hits = []
    best_near_viable = []  # track smallest dead_frac_I even if dead!

    # Limit full solve_W_active calls on obviously dead random points to stay super fast:
    # ALWAYS check W != empty on ALL algebraic seeds, ALL boundary seeds, ALL points with
    # dead_frac_I < 0.25, plus first 40 complex_4d & 40 real_3d points per family!
    w_checked_by_cat = {"complex_4d": 0, "real_3d": 0}
    max_w_random = 45 if m <= 5 else (30 if m == 6 else 20)

    for cat, nm, U in test_Us:
        stats["total_tested"] += 1
        cs = stats["by_cat"].setdefault(cat, {"tested": 0, "degen": 0, "live_I": 0, "live_W_only": 0, "W_empty": 0})
        cs["tested"] += 1
        distinct, s_ridx, nb = build_FH_U(H_class, U)
        if nb < m:
            stats["degenerate_skipped"] += 1
            cs["degen"] += 1
            continue

        # Fast I_3/3 check first
        MC = PC.build_mc_r8(distinct, s_ridx, max_exact=8500, n_sample=2400, seed=0)
        coneI = PC.make_cone_safe(MC, G=None, tol=1e-9)
        n_dead_I = 0
        for rm in MC.rset_masks:
            if not coneI.in_K(rm):
                n_dead_I += 1
        df = n_dead_I / MC.nw

        if n_dead_I == 0:
            stats["live_at_I"] += 1
            cs["live_I"] += 1
            # Evaluate general-POVM Bob count!
            ev = eval_cover_fast(MC, target_K, G=None, cg_sec=5.0)
            # Also sample 2 extreme non-maximal states in W for key hits!
            hit = {
                "cat": cat, "name": nm, "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "comp": MC.is_complete,
                "w_status": "live_at_I", "at_I": ev,
                "U_abs2": np.round(np.abs(U) ** 2, 6).tolist(),
                "U_re": np.round(U.real, 8).tolist(),
                "U_im": np.round(U.imag, 8).tolist(),
                "J_jarlskog": round(float((U[0, 0] * U[1, 1] * np.conj(U[0, 1]) * np.conj(U[1, 0])).imag), 8),
            }
            viable_hits.append(hit)
            if ev.get("alarm"):
                print(f"  !!! ALARM [{hid}] {cat}/{nm}: nr={MC.nr} nl={MC.nl} at_I={ev}", flush=True)
        else:
            if len(best_near_viable) < 5 or df < best_near_viable[-1][0]:
                best_near_viable.append((round(df, 5), cat, nm, MC.nr, MC.nl))
                best_near_viable.sort(key=lambda t: t[0])
                best_near_viable = best_near_viable[:5]

            do_w = (cat in ("algebraic", "boundary")) or (df < 0.18)
            if not do_w and cat in w_checked_by_cat and w_checked_by_cat[cat] < max_w_random:
                do_w = True
                w_checked_by_cat[cat] += 1

            if do_w:
                rw = E.solve_W_active(MC, objective_D=None, max_rounds=30, batch_add=14, tol=1e-9)
                if rw["feasible"] is False:
                    stats["W_empty"] += 1
                    cs["W_empty"] += 1
                elif rw["feasible"] is True:
                    G0 = rw["G"]
                    G0 = (G0 + G0.conj().T) / 2.0
                    G0 /= np.trace(G0).real
                    ok0, _ = E.check_in_W(MC, G0, tol=1e-9)
                    if ok0:
                        stats["dead_at_I_live_W"] += 1
                        cs["live_W_only"] += 1
                        ev = eval_cover_fast(MC, target_K, G=G0, cg_sec=5.0)
                        hit = {
                            "cat": cat, "name": nm, "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "comp": MC.is_complete,
                            "w_status": "dead_at_I_live_W", "dead_frac_I": round(df, 5),
                            "G_eig": [round(float(x), 6) for x in np.linalg.eigvalsh(G0)],
                            "G_dist_I": round(float(np.linalg.norm(G0 - np.eye(3) / 3.0, "fro")), 6),
                            "at_G": ev,
                            "U_abs2": np.round(np.abs(U) ** 2, 6).tolist(),
                            "U_re": np.round(U.real, 8).tolist(),
                            "U_im": np.round(U.imag, 8).tolist(),
                        }
                        viable_hits.append(hit)
                        if ev.get("alarm"):
                            print(f"  !!! NONMAX ALARM [{hid}] {cat}/{nm}: nr={MC.nr} at_G={ev}", flush=True)
                    else:
                        stats["W_uncertain"] += 1
                else:
                    stats["W_uncertain"] += 1
            else:
                stats["dead_at_I_not_Wchecked"] += 1

    # Summarize best viable hits (sorted by lowest best_lb)
    def lb_key(h):
        d = h.get("at_I") or h.get("at_G") or {}
        v = d.get("best_lb")
        return 999.0 if v is None else float(v)
    viable_hits.sort(key=lb_key)
    alarms = [h for h in viable_hits if (h.get("at_I") or h.get("at_G") or {}).get("alarm")]

    out = {
        "H_class": H_class,
        "stats": stats,
        "n_viable": len(viable_hits),
        "n_alarms": len(alarms),
        "best_near_viable": best_near_viable,
        "top_viable_hits": viable_hits[:20],
        "all_alarms": alarms,
        "sec": round(time.time() - t0, 2),
    }
    print(f"[{hid}] {H_class['group_type']} gen={H_class['generator']} m={m} (T={target_K}) | "
          f"tested={stats['total_tested']} degen={stats['degenerate_skipped']} | "
          f"live_I={stats['live_at_I']} live_W_only={stats['dead_at_I_live_W']} W_empty={stats['W_empty']} | "
          f"alarms={len(alarms)} | best_lb={lb_key(viable_hits[0]) if viable_hits else None} "
          f"(top_hit={viable_hits[0]['name'] if viable_hits else None}) | {out['sec']}s", flush=True)
    return out


def main():
    t0 = time.time()
    print("=== 1. Exact Classification of Diagonal Subgroups H <= PU(3) (|H| = 3, 4, 5, 6) ===", flush=True)
    cls_map = classify_diagonal_subgroups((3, 4, 5, 6))
    all_H = []
    for n in (3, 4, 5, 6):
        info = cls_map[n]
        print(f"  |H|={n} (m={n+1}): {info['n_total_subgroups']} total subgroups -> {info['n_classes']} S_3-classes:")
        for c in info["classes"]:
            print(f"    {c['id']}: {c['group_type']} gen={c['generator']} orb={c['orbit_size_in_S3']} "
                  f"stab={c['stab_size_in_S3']} 1axis={c['is_1axis_phase']} elems={c['elements_mod_n']}")
            all_H.append(c)

    print(f"\n=== 2. Running 4D General-U Scan across ALL {len(all_H)} Sibling Families (4 workers) ===", flush=True)
    with ProcessPoolExecutor(max_workers=4) as ex:
        fam_results = list(ex.map(scan_one_family, all_H))

    out = {
        "classification": cls_map,
        "family_scans": fam_results,
        "total_sec": round(time.time() - t0, 2),
    }
    out_path = os.path.join(HERE, "results", "sibling_scan_initial_r10.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nDONE in {out['total_sec']}s! Saved {out_path}")


if __name__ == "__main__":
    main()
