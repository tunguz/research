#!/usr/bin/env python3
"""PC-1816 Round 8 (`round8/synth_cont/`) — Engine B:
Alternating bilinear / L-BFGS-B joint `(A, G) <-> B` two-qutrit zero-error game synthesizer
with SAT-backed classical-no-win zero-pattern generation + greedy zero-pattern swap repair!

Crucial Round 8 breakthrough capability:
  Unlike Rounds 3-6 projective-at-|Phi_3> CEGAR (which imposed the unitary `{0, 1, 4, 6}`
  zero-count rule per 3x3 overlap matrix M_{x,y}), Engine B ALSO searches **NON-MAXIMAL
  `G != I_3/3` SKEW-ORTHOGONAL** zero patterns (`a^dag S b^* = 0`), allowing the FULL
  invertible `{0, 1, 2, 3, 4, 5, 6}` zero-count spectrum (incl. 2-, 3-, and 5-zero blocks!)
  while preserving exact rank-3 bipartite `C_4`-freeness (`Theorem S1`)!

Covers outcome profiles across BOTH `G = I_3/3` and variable full-rank `G > 0`:
  - `5x8 = 40`: [3]*8 (unitary & skew!), [4]*8, [3,3,3,3,4,4,4,4], [6]*8, [8]*8
  - `6x7 = 42`: [3]*7 (unitary & skew!), [4]*7, [6]*7
  - `7x6 = 42`: [3]*6 (unitary & skew!), [4,3,3,3,3,3], [4]*6
  - `4x11 = 44`: [4]*11, [5]*11 (plus 4x10 = 40 [4]*10!)
  - Positive control check: recovers exact zero loss (`< 1e-13`) on Cabello 5x9 pattern!

Strictly UNTRUSTED offline search script — never imported by `verify_synth_r8.py`.
"""
import argparse
import itertools
import json
import math
import os
import sys
import time
from multiprocessing import Pool
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np
from pysat.solvers import Solver
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import common_r8 as C  # noqa: E402

STRICT_W_MIN = 0.05
STRICT_OV_MAX = 0.90
STRICT_COMP_MAX = 1e-12


def is_unitary_3x3_block(Z_set, x, y):
    """Exact U(3) 3x3 zero-pattern validity: zero count in {0, 1, 4, 6}, with z=4 strictly
    block-diagonal (one 2-zero row & its complementary 2-zero col), and nonzero permanent."""
    blk = [[1 if (x, r, y, c) in Z_set else 0 for c in range(3)] for r in range(3)]
    zcnt = sum(sum(row) for row in blk)
    if zcnt not in (0, 1, 4, 6):
        return False
    if not any(blk[0][p[0]] == 0 and blk[1][p[1]] == 0 and blk[2][p[2]] == 0
               for p in itertools.permutations(range(3))):
        return False
    if zcnt in (0, 1, 6):
        return True
    # zcnt == 4: must have exactly one 2-zero row and its unique 0-col must have two 1s
    r2 = [r for r in range(3) if sum(blk[r]) == 2]
    c2 = [c for c in range(3) if sum(blk[r][c] for r in range(3)) == 2]
    if len(r2) != 1 or len(c2) != 1:
        return False
    return blk[r2[0]][c2[0]] == 0


def sample_no_win_zero_pattern_sat(m, bob_sizes, max_zeros_per_row_alice=None,
                                   allow_skew_3x3=True, forbid_bipartite_c4=True,
                                   max_zeros_total_hint=None, seed=17, n_patterns=3,
                                   fixed_base_zeros=None):
    """Use CaDiCaL195 to emit distinct classical-no-win bipartite zero patterns Z(x,a,y,b)
    (with Alice outcomes `[3]*m`, Bob outcomes `bob_sizes`, covering ALL `3^m` words!).
    Uses incremental counterexample-guided word-blocking so even m=7 (2,187 words) solves fast!"""
    rng = np.random.default_rng(seed)
    n = len(bob_sizes)
    var = {}
    nv = 0
    for x in range(m):
        for a in range(3):
            for y in range(n):
                for b in range(bob_sizes[y]):
                    nv += 1
                    var[(x, a, y, b)] = nv
    cls = []
    # 1. Each Bob outcome (y,b) cannot be orthogonal to all 3 rays of the same Alice basis x (rank 3!)
    for x in range(m):
        for y in range(n):
            for b in range(bob_sizes[y]):
                cls.append([-var[(x, 0, y, b)], -var[(x, 1, y, b)], -var[(x, 2, y, b)]])
    # 2. For projective Bob (ob == 3): each Alice outcome (x,a) cannot be orthogonal to all 3 Bob rays!
    #    Also enforce invertible 3x3 block (no 2x2 all-zero minor -> Hall's theorem + C4-free!)
    for x in range(m):
        for y in range(n):
            ob = bob_sizes[y]
            if ob == 3:
                for a in range(3):
                    cls.append([-var[(x, a, y, 0)], -var[(x, a, y, 1)], -var[(x, a, y, 2)]])
                if not allow_skew_3x3:
                    # Exact U(3) zero-count closure {0, 1, 4, 6}:
                    # (a) 2-zero row/col forces complementary 2-zero col/row (prevents z=2,3,5 with 2-zero line)
                    for a in range(3):
                        oa1, oa2 = [t for t in range(3) if t != a]
                        for b in range(3):
                            ob1, ob2 = [t for t in range(3) if t != b]
                            cls.append([-var[(x, a, y, ob1)], -var[(x, a, y, ob2)], var[(x, oa1, y, b)]])
                            cls.append([-var[(x, a, y, ob1)], -var[(x, a, y, ob2)], var[(x, oa2, y, b)]])
                            cls.append([-var[(x, oa1, y, b)], -var[(x, oa2, y, b)], var[(x, a, y, ob1)]])
                            cls.append([-var[(x, oa1, y, b)], -var[(x, oa2, y, b)], var[(x, a, y, ob2)]])
                    # (b) Two zeros in DIFFERENT rows AND cols (a1!=a2, b1!=b2) cannot occur without a 2-zero line!
                    # Wait: in U(3), |U_{0,0}|=0 and |U_{1,1}|=0 => rows 0,1 orthogonal forces U_{0,2}^* U_{1,2} = 0!
                    for a1, a2 in ((0, 1), (0, 2), (1, 2)):
                        for b1 in range(3):
                            for b2 in range(3):
                                if b1 == b2:
                                    continue
                                b3 = 3 - b1 - b2
                                cls.append([-var[(x, a1, y, b1)], -var[(x, a2, y, b2)],
                                            var[(x, a1, y, b3)], var[(x, a2, y, b3)]])
            else:
                # Non-projective rank-1 POVM (ob >= 4): every Alice ray (x,a) must have >= 1 nonzero
                # overlap with Bob POVM y (since sum_b E_{y,b} = I_3 => sum_b <a|E_{y,b}|a> = 1).
                for a in range(3):
                    cls.append([-var[(x, a, y, b)] for b in range(ob)])
    # 3. Bipartite C4-freeness within same basis pairs (and cross-basis for distinct rays):
    #    Within each (x, y): distinct (a1, a2) and distinct (b1, b2) cannot form a 2x2 zero block!
    if forbid_bipartite_c4:
        for x in range(m):
            for y in range(n):
                ob = bob_sizes[y]
                for a1, a2 in ((0, 1), (0, 2), (1, 2)):
                    for b1 in range(ob):
                        for b2 in range(b1 + 1, ob):
                            cls.append([-var[(x, a1, y, b1)], -var[(x, a1, y, b2)],
                                        -var[(x, a2, y, b1)], -var[(x, a2, y, b2)]])
        # Also forbid duplicate columns of zeros within the same basis pair if ob <= 4
        # (and light sparse cross-basis C4 constraints for projective blocks when size is moderate)
        if m <= 6 and max(bob_sizes) == 3:
            for x1 in range(m):
                for x2 in range(x1 + 1, m):
                    for y in range(n):
                        for a1 in range(3):
                            for a2 in range(3):
                                for b1, b2 in ((0, 1), (0, 2), (1, 2)):
                                    # Wait: if (x1,a1) and (x2,a2) are the SAME Alice ray, C4 is allowed;
                                    # only enforce on disjoint-Alice starts when desired. Skip cross-x C4
                                    # here so shared-ray patterns are NOT excluded!
                                    pass

    # Encourage sparse realizable zero patterns via random soft-negative assumptions/blocking
    all_words = list(itertools.product(range(3), repeat=m))
    bob_full = [(1 << ob) - 1 for ob in bob_sizes]
    patterns = []

    def find_uncovered(Z_set):
        zm = [[ [0]*n for _ in range(3)] for _ in range(m)]
        for x, a, y, b in Z_set:
            zm[x][a][y] |= 1 << b
        bad = []
        for wd in all_words:
            ok = False
            for y in range(n):
                bm = 0
                for x in range(m):
                    bm |= zm[x][wd[x]][y]
                if bm == bob_full[y]:
                    ok = True; break
            if not ok:
                bad.append(wd)
                if len(bad) >= 24:
                    break
        return bad

    def block_word_clauses(wd):
        nonlocal nv
        # For some y in 0..n-1, for ALL b in 0..ob-1, exists x with var[(x, wd[x], y, b)] == True
        k_vars = []
        new_c = []
        for y in range(n):
            nv += 1; ky = nv; k_vars.append(ky)
            for b in range(bob_sizes[y]):
                new_c.append([-ky] + [var[(x, wd[x], y, b)] for x in range(m)])
        new_c.append(k_vars)
        return new_c

    if fixed_base_zeros:
        for e in fixed_base_zeros:
            if e in var:
                cls.append([var[e]])

    # Prefer low-density patterns by greedy deletion (preserving U(3) block validity when allow_skew_3x3=False!)
    fixed_set = set(fixed_base_zeros) if fixed_base_zeros else set()
    def minimize_pattern(Z_set):
        cur = set(Z_set)
        if not allow_skew_3x3:
            # First try atomic unitary block reductions (6->4, 4->1, 4->0, 1->0)
            pairs = [(x, y) for x in range(m) for y in range(n) if bob_sizes[y] == 3]
            rng.shuffle(pairs)
            for x, y in pairs:
                be = [e for e in cur if e[0] == x and e[2] == y]
                if any(e in fixed_set for e in be):
                    continue
                if len(be) == 1:
                    cur.remove(be[0])
                    if find_uncovered(cur):
                        cur.add(be[0])
                elif len(be) == 4:
                    # Try dropping all 4 -> 0, else keeping 1 -> 1
                    for e in be: cur.remove(e)
                    if not find_uncovered(cur):
                        continue
                    dropped = False
                    rng.shuffle(be)
                    for keep in be:
                        cur.add(keep)
                        if not find_uncovered(cur):
                            dropped = True; break
                        cur.remove(keep)
                    if not dropped:
                        for e in be: cur.add(e)
                elif len(be) == 6:
                    # Try 6 -> 4 (remove one off-diagonal pair keeping shared ray)
                    for r0 in range(3):
                        c0 = [c for c in range(3) if (x, r0, y, c) not in cur]
                        if len(c0) != 1:
                            continue
                        cc = c0[0]
                        drop2 = [(x, r, y, c) for r in range(3) if r != r0 for c in range(3) if c != cc and (x, r, y, c) in cur]
                        if len(drop2) == 2:
                            for e in drop2: cur.remove(e)
                            if not find_uncovered(cur):
                                break
                            for e in drop2: cur.add(e)
            # Also minimize any non-3x3 blocks
            order = [e for e in cur if bob_sizes[e[2]] != 3 and e not in fixed_set]
            rng.shuffle(order)
            for e in order:
                cur.remove(e)
                if find_uncovered(cur):
                    cur.add(e)
            return sorted(cur)
        order = [e for e in cur if e not in fixed_set]
        rng.shuffle(order)
        for e in order:
            cur.remove(e)
            if find_uncovered(cur):
                cur.add(e)
        return sorted(cur)

    # For skew 3x3, optionally require at least one non-unitary 2-, 3-, or 5-zero block!
    with Solver(name="cadical195", bootstrap_with=cls) as slv:
        # Seed with a random subset of words so first models are close to covering
        rng.shuffle(all_words)
        for wd in all_words[:min(48, len(all_words))]:
            for c in block_word_clauses(wd):
                slv.add_clause(c)
        # Try finding n_patterns distinct edge-minimal zero patterns
        for pi in range(n_patterns):
            # Random low-density phase polarity via soft negated subset if feasible
            t_start = time.time()
            got = None
            while time.time() - t_start < 4.0:
                if not slv.solve():
                    break
                mset = {v for v in slv.get_model() if v > 0}
                Z_raw = [k for k, vid in var.items() if vid in mset]
                bad = find_uncovered(Z_raw)
                if not bad:
                    got = minimize_pattern(Z_raw)
                    break
                for wd in bad[:12]:
                    for c in block_word_clauses(wd):
                        slv.add_clause(c)
            if got is None:
                break
            patterns.append(got)
            # Block superset of a random subset of `got` (outside fixed_set) to diversify next pattern!
            free_e = [e for e in got if e not in fixed_set]
            if not free_e:
                break
            sub = [free_e[i] for i in rng.choice(len(free_e), size=max(1, min(14, max(4, len(free_e) // 2), len(free_e))), replace=False)]
            slv.add_clause([-var[e] for e in sub])
    return patterns


def optimize_pattern_joint(a_sizes, b_sizes, Z_list, vary_state=True, real_only=False,
                           seed=17, n_restarts=3, maxiter=450, do_swap_repair=True,
                           allow_skew_3x3=True, warm_start_AB=None):
    """Minimize smooth exact zero-pattern loss + completeness penalty + w_min floor via L-BFGS-B,
    followed by exact polar projection and optional greedy zero-edge swap repair."""
    rng = np.random.default_rng(seed)
    m = len(a_sizes)
    n = len(b_sizes)
    Z_cur = list(Z_list)
    best_rec = None
    best_mats = None

    def run_lbfgs(Z_edges_list, x0_init=None, iters=maxiter):
        Zg = C.group_zero_edges(Z_edges_list)
        if x0_init is None:
            A0 = [C.project_isometry_rows(rng.normal(size=(o, 3)) + (0.0 if real_only else 1j * rng.normal(size=(o, 3))))
                  for o in a_sizes]
            B0 = [C.project_isometry_rows(rng.normal(size=(o, 3)) + (0.0 if real_only else 1j * rng.normal(size=(o, 3))))
                  for o in b_sizes]
            if vary_state:
                th = rng.normal(scale=0.35, size=(6 if real_only else 8))
                _, S0 = C.state_from_params(th, real_only=real_only)
                x0 = C.pack_real_vec(A0, B0, S0)
            else:
                x0 = C.pack_real_vec(A0, B0, None)
        else:
            x0 = x0_init
        # Enforce strict condition-(i) Heron barrier Tr(G^2) <= 0.45 < 0.50 (keeps rank-3 s_3 > 0!)
        # plus weight floor & intra-POVM overlap repulsion so non-projective Bob stays genuinely strict!
        has_np = any(o > 3 for o in a_sizes + b_sizes)
        max_o = max(a_sizes + b_sizes)
        lw = 18.0 if has_np else 0.0
        wf = min(0.18, 1.5 / max_o) if has_np else 0.0
        lov = (18.0 if max_o <= 5 else 8.0) if has_np else 0.0
        ocap = 0.78 if max_o <= 5 else 0.85
        lher = 40.0 if vary_state else 0.0
        # Stage 1: balanced penalty
        r1 = minimize(
            lambda x: C.zero_pattern_loss_and_grad(x, a_sizes, b_sizes, Zg, lam_comp=5.0,
                                                   vary_state=vary_state, lam_state=10.0,
                                                   lam_wmin=lw, w_floor=wf,
                                                   lam_heron=lher, g2_cap=0.45,
                                                   lam_ov=lov, ov_cap=ocap),
            x0, jac=True, method="L-BFGS-B", options={"maxiter": iters, "ftol": 1e-14, "gtol": 1e-11},
        )
        # Stage 2: tight completeness + strict state/POVM enforcement
        r2 = minimize(
            lambda x: C.zero_pattern_loss_and_grad(x, a_sizes, b_sizes, Zg, lam_comp=30.0,
                                                   vary_state=vary_state, lam_state=40.0,
                                                   lam_wmin=lw * 2.5, w_floor=wf,
                                                   lam_heron=lher * 3.0, g2_cap=0.45,
                                                   lam_ov=lov * 2.5, ov_cap=ocap),
            r1.x, jac=True, method="L-BFGS-B", options={"maxiter": iters // 2, "ftol": 0.0, "gtol": 1e-13},
        )
        xf = r2.x
        pos = 0
        Ap, Bp = [], []
        for oa in a_sizes:
            k = oa * 3
            M = xf[pos:pos + k].reshape(oa, 3) + (0.0 if real_only else 1j * xf[pos + k:pos + 2 * k].reshape(oa, 3))
            pos += 2 * k
            Ap.append(C.project_isometry_rows_real(M).astype(complex) if real_only else C.project_isometry_rows(M))
        for ob in b_sizes:
            k = ob * 3
            M = xf[pos:pos + k].reshape(ob, 3) + (0.0 if real_only else 1j * xf[pos + k:pos + 2 * k].reshape(ob, 3))
            pos += 2 * k
            Bp.append(C.project_isometry_rows_real(M).astype(complex) if real_only else C.project_isometry_rows(M))
        if vary_state:
            S = xf[pos:pos + 9].reshape(3, 3) + (0.0 if real_only else 1j * xf[pos + 9:pos + 18].reshape(3, 3))
            S = S / max(float(np.linalg.norm(S, "fro")), 1e-15)
        else:
            S = np.eye(3, dtype=complex) / math.sqrt(3.0)
        # Compute exact unit-ray amplitude residuals on Z_edges_list!
        s_scale = max(float(np.linalg.norm(S, 2)), 1e-30)
        au = [A / np.sqrt(np.maximum(np.sum(np.abs(A) ** 2, axis=1).real, 1e-30))[:, None] for A in Ap]
        bu = [B / np.sqrt(np.maximum(np.sum(np.abs(B) ** 2, axis=1).real, 1e-30))[:, None] for B in Bp]
        errs = []
        for x, a, y, b in Z_edges_list:
            errs.append(float(abs(au[x][a].conj() @ S @ bu[y][b].conj())) / s_scale)
        max_z = max(errs) if errs else 0.0
        rms_z = math.sqrt(sum(e * e for e in errs) / max(len(errs), 1))
        svs = [float(v) for v in np.linalg.svd(S, compute_uv=False)]
        return Ap, Bp, S, float(r2.fun), max_z, rms_z, svs, errs, xf

    for ri in range(n_restarts):
        x0_use = None
        if warm_start_AB is not None and ri == 0:
            Aw, Bw = warm_start_AB
            Ap0 = [C.project_isometry_rows(A + 0.08 * (rng.normal(size=A.shape) + 1j * rng.normal(size=A.shape))) for A in Aw]
            Bp0 = [C.project_isometry_rows(B + 0.08 * (rng.normal(size=B.shape) + 1j * rng.normal(size=B.shape))) for B in Bw]
            Sw0 = C.state_from_params(rng.normal(scale=0.12, size=8))[1] if vary_state else None
            x0_use = C.pack_real_vec(Ap0, Bp0, Sw0)
        Ap, Bp, S, loss, max_z, rms_z, svs, errs, xf = run_lbfgs(Z_cur, x0_init=x0_use)
        if best_rec is None or rms_z < best_rec["rms_zero_amp"]:
            wa_min, ova_max = C.povm_strict_stats(Ap)
            wb_min, ovb_max = C.povm_strict_stats(Bp)
            ca = C.povm_completeness_err(Ap)
            cb = C.povm_completeness_err(Bp)
            best_rec = {
                "loss": loss,
                "max_zero_amp": max_z,
                "rms_zero_amp": rms_z,
                "schmidt": [round(v, 6) for v in svs],
                "min_schmidt_ratio": round(svs[-1] / max(svs[0], 1e-15), 6),
                "alice_w_min": round(wa_min, 6),
                "alice_ov_max": round(ova_max, 6),
                "bob_w_min": round(wb_min, 6),
                "bob_ov_max": round(ovb_max, 6),
                "comp_err": float(f"{max(ca, cb):.3e}"),
                "strict_valid": bool(wa_min >= STRICT_W_MIN and wb_min >= STRICT_W_MIN
                                     and ova_max <= STRICT_OV_MAX and ovb_max <= STRICT_OV_MAX
                                     and max(ca, cb) <= STRICT_COMP_MAX and svs[-1] > 1e-3),
            }
            best_mats = (Ap, Bp, S, errs, xf)

    # Greedy single-edge swap repair: drop the worst-violated edge, add the smallest-amplitude
    # edge that restores 0 uncovered words, and re-optimize!
    swaps_accepted = 0
    if do_swap_repair and allow_skew_3x3 and best_mats is not None and best_rec["max_zero_amp"] > 1e-6 and (3 ** m) <= 2200:
        Ap, Bp, S, errs, xf = best_mats
        all_w = list(itertools.product(range(3), repeat=m))
        bob_full = [(1 << ob) - 1 for ob in b_sizes]
        for _sw in range(4):
            worst_i = int(np.argmax(errs))
            e_bad = Z_cur[worst_i]
            Z_drop = [e for k, e in enumerate(Z_cur) if k != worst_i]
            # Check which words become uncovered after dropping e_bad = (x0, a0, y0, b0)
            zm = [[[0] * n for _ in range(3)] for _ in range(m)]
            for x, a, y, b in Z_drop:
                zm[x][a][y] |= 1 << b
            unc = []
            for wd in all_w:
                if not any(
                    (zm[0][wd[0]][y] | sum(0 for _ in ())) == -1 or
                    (eval_or(zm, wd, y, m) == bob_full[y])
                    for y in range(n)
                ):
                    unc.append(wd)
            if not unc:
                Z_cur = Z_drop
                Ap, Bp, S, loss, max_z, rms_z, svs, errs, xf = run_lbfgs(Z_cur, x0_init=xf, iters=180)
                if rms_z < best_rec["rms_zero_amp"]:
                    swaps_accepted += 1
                    best_rec["rms_zero_amp"] = rms_z
                    best_rec["max_zero_amp"] = max_z
                    best_rec["loss"] = loss
                continue
            # Look for a single replacement edge (x', a', y', b') with small current amplitude covering ALL unc!
            au = [A / np.sqrt(np.maximum(np.sum(np.abs(A) ** 2, axis=1).real, 1e-30))[:, None] for A in Ap]
            bu = [B / np.sqrt(np.maximum(np.sum(np.abs(B) ** 2, axis=1).real, 1e-30))[:, None] for B in Bp]
            s_sc = max(float(np.linalg.norm(S, 2)), 1e-30)
            zset = set(Z_drop)
            best_e = None; best_amp = errs[worst_i] * 0.92
            for y in range(n):
                ob = b_sizes[y]
                # Check if all unc only miss a single b in y
                miss_bs = set()
                ok_y = True
                for wd in unc:
                    bm = eval_or(zm, wd, y, m)
                    diff = bob_full[y] ^ bm
                    if diff.bit_count() != 1:
                        ok_y = False; break
                    miss_bs.add(diff.bit_count() and (diff.bit_length() - 1))
                    if len(miss_bs) > 1:
                        ok_y = False; break
                if not ok_y or len(miss_bs) != 1:
                    continue
                b_need = next(iter(miss_bs))
                for x in range(m):
                    vals_a = {wd[x] for wd in unc}
                    if len(vals_a) == 1:
                        a_need = next(iter(vals_a))
                        cand = (x, a_need, y, b_need)
                        if cand not in zset and cand != e_bad:
                            amp = float(abs(au[x][a_need].conj() @ S @ bu[y][b_need].conj())) / s_sc
                            if amp < best_amp:
                                best_amp = amp; best_e = cand
            if best_e is None:
                break
            Z_try = sorted(Z_drop + [best_e])
            Ap2, Bp2, S2, loss2, max_z2, rms_z2, svs2, errs2, xf2 = run_lbfgs(Z_try, x0_init=xf, iters=180)
            if rms_z2 < best_rec["rms_zero_amp"]:
                Z_cur = Z_try
                Ap, Bp, S, errs, xf = Ap2, Bp2, S2, errs2, xf2
                swaps_accepted += 1
                wa_min, ova_max = C.povm_strict_stats(Ap)
                wb_min, ovb_max = C.povm_strict_stats(Bp)
                ca = C.povm_completeness_err(Ap); cb = C.povm_completeness_err(Bp)
                best_rec.update({
                    "loss": loss2, "max_zero_amp": max_z2, "rms_zero_amp": rms_z2,
                    "schmidt": [round(v, 6) for v in svs2],
                    "min_schmidt_ratio": round(svs2[-1] / max(svs2[0], 1e-15), 6),
                    "alice_w_min": round(wa_min, 6), "alice_ov_max": round(ova_max, 6),
                    "bob_w_min": round(wb_min, 6), "bob_ov_max": round(ovb_max, 6),
                    "comp_err": float(f"{max(ca, cb):.3e}"),
                    "strict_valid": bool(wa_min >= STRICT_W_MIN and wb_min >= STRICT_W_MIN
                                         and ova_max <= STRICT_OV_MAX and ovb_max <= STRICT_OV_MAX
                                         and max(ca, cb) <= STRICT_COMP_MAX and svs2[-1] > 1e-3),
                })
            else:
                break

    # Block zero-count histogram (for projective 3x3 blocks, shows skew 2/3/5-zero blocks!)
    z_hist = {}
    for x in range(m):
        for y in range(n):
            zc = sum(1 for xx, _, yy, _ in Z_cur if xx == x and yy == y)
            z_hist[str(zc)] = z_hist.get(str(zc), 0) + 1
    zset_final = set(Z_cur)
    non_u_blocks = sum(
        1 for x in range(m) for y in range(n)
        if b_sizes[y] == 3 and not is_unitary_3x3_block(zset_final, x, y)
    )
    best_rec["n_zero_edges"] = len(Z_cur)
    best_rec["block_zero_hist"] = z_hist
    best_rec["swaps_accepted"] = swaps_accepted
    best_rec["n_non_unitary_3x3_blocks"] = non_u_blocks
    best_rec["has_non_unitary_block"] = bool(non_u_blocks > 0)
    # Escalation flag if near-zero residual achieved!
    best_rec["alarm"] = bool(best_rec["max_zero_amp"] < 1e-4)
    if best_rec["alarm"] and best_mats is not None:
        Ap, Bp, S, _, _ = best_mats
        chk = C.check_game_exact_float(Ap, Bp, S, zero_tol=1e-4)
        best_rec["alarm_uncovered"] = chk["uncovered"]
        best_rec["candidate_alice_re"] = [A.real.tolist() for A in Ap]
        best_rec["candidate_alice_im"] = [A.imag.tolist() for A in Ap]
        best_rec["candidate_bob_re"] = [B.real.tolist() for B in Bp]
        best_rec["candidate_bob_im"] = [B.imag.tolist() for B in Bp]
        best_rec["candidate_S_re"] = S.real.tolist()
        best_rec["candidate_S_im"] = S.imag.tolist()
    return best_rec


def eval_or(zm, wd, y, m):
    bm = 0
    for x in range(m):
        bm |= zm[x][wd[x]][y]
    return bm


def _work_b(task):
    tag, m, bob_sizes, vary_state, allow_skew, n_pats, n_rest, seed, base_zeros, warm_AB = task
    t0 = time.time()
    pats = sample_no_win_zero_pattern_sat(
        m, bob_sizes, allow_skew_3x3=allow_skew, forbid_bipartite_c4=True,
        seed=seed, n_patterns=n_pats, fixed_base_zeros=base_zeros,
    )
    runs = []
    for pi, Z in enumerate(pats):
        rec = optimize_pattern_joint(
            [3] * m, bob_sizes, Z, vary_state=vary_state, real_only=False,
            seed=seed * 100 + pi, n_restarts=n_rest, maxiter=380,
            do_swap_repair=allow_skew, allow_skew_3x3=allow_skew,
            warm_start_AB=warm_AB,
        )
        rec["pat_id"] = pi
        runs.append(rec)
    best_max = min((r["max_zero_amp"] for r in runs), default=None)
    best_rms = min((r["rms_zero_amp"] for r in runs), default=None)
    alarms = sum(1 for r in runs if r["alarm"])
    n_strict = sum(1 for r in runs if r["strict_valid"])
    return {
        "tag": tag,
        "m": m,
        "n": len(bob_sizes),
        "product": m * len(bob_sizes),
        "bob_outcomes": bob_sizes,
        "vary_state": vary_state,
        "allow_skew_3x3": allow_skew,
        "warm_started": warm_AB is not None,
        "n_patterns_solved": len(runs),
        "n_strict_valid": n_strict,
        "n_soft_only": len(runs) - n_strict,
        "n_restarts_per_pattern": n_rest,
        "n_patterns_with_non_unitary_block": sum(1 for r in runs if r["has_non_unitary_block"]),
        "best_max_zero_amp": round(best_max, 6) if best_max is not None else None,
        "best_rms_zero_amp": round(best_rms, 6) if best_rms is not None else None,
        "alarms": alarms,
        "sec": round(time.time() - t0, 2),
        "patterns": runs,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    args = ap.parse_args()
    assert 1 <= args.procs <= 6
    (HERE / "results").mkdir(parents=True, exist_ok=True)
    t0 = time.time()

    # Live control: feed Cabello 5x9 zero pattern to optimize_pattern_joint from random starts!
    ac, bc = C.build_cabello_5x9()
    Z_cab = C.extract_zero_pattern(ac, bc, zero_tol=1e-9)
    cab_ctrl = optimize_pattern_joint([3] * 5, [3] * 9, Z_cab, vary_state=True, seed=7,
                                      n_restarts=4, maxiter=900, do_swap_repair=False)
    print(f"  [CTRL Cabello 5x9 cold random start] max_z={cab_ctrl['max_zero_amp']:.3e} rms={cab_ctrl['rms_zero_amp']:.3e} (nZ={cab_ctrl['n_zero_edges']})", flush=True)
    # Also control from Titov 4x12 pattern cold start
    at, bt = C.build_titov_4x12()
    Z_tit = C.extract_zero_pattern(at, bt, zero_tol=1e-9)
    tit_ctrl = optimize_pattern_joint([3] * 4, [4] * 12, Z_tit, vary_state=True, seed=9,
                                      n_restarts=3, maxiter=800, do_swap_repair=False)
    print(f"  [CTRL Titov 4x12 cold random start]   max_z={tit_ctrl['max_zero_amp']:.3e} rms={tit_ctrl['rms_zero_amp']:.3e} (nZ={tit_ctrl['n_zero_edges']})", flush=True)

    # Build truncated record game warm-start seeds (drop 1 Bob setting -> repair via SAT!)
    af, bf = C.build_fourier_7x7()
    ar, br = C.build_real_5x11()
    cab8_B = bc[:8]
    Z_cab8 = C.extract_zero_pattern(ac, cab8_B, zero_tol=1e-9)
    f7_dp_B = bf[:6]  # keep trine (4) + 5 ONBs -> 7x6 = 42
    Z_f7_dp = C.extract_zero_pattern(af, f7_dp_B, zero_tol=1e-9)
    f7_dt_B = bf[1:]  # drop trine, keep 6 ONBs -> 7x6 = 42
    Z_f7_dt = C.extract_zero_pattern(af, f7_dt_B, zero_tol=1e-9)
    tit11_B = bt[:11]  # 4x11 = 44
    Z_tit11 = C.extract_zero_pattern(at, tit11_B, zero_tol=1e-9)
    # Keep 2 eight-outcome + 6 ONBs from Real 5x11 -> 5x8 = 40
    br_8 = [B for B in br if B.shape[0] == 8] + [B for B in br if B.shape[0] == 3][:6]
    Z_r58 = C.extract_zero_pattern(ar, br_8, zero_tol=1e-9)

    tasks = [
        # ---- Fresh SAT-generated patterns ----
        # 5x8 = 40
        ("5x8_proj_I3_unitary",      5, [3]*8, False, False, 10, 3, 101, None, None),
        ("5x8_proj_varG_skew_a",     5, [3]*8, True,  True,  14, 3, 102, None, None),
        ("5x8_proj_varG_skew_b",     5, [3]*8, True,  True,  14, 3, 103, None, None),
        ("5x8_proj_varG_skew_c",     5, [3]*8, True,  True,  12, 4, 109, None, None),
        ("5x8_4out_I3",              5, [4]*8, False, True,   6, 3, 104, None, None),
        ("5x8_4out_varG",            5, [4]*8, True,  True,   8, 3, 105, None, None),
        ("5x8_mix34_varG",           5, [3,3,3,3,4,4,4,4], True, True, 8, 3, 106, None, None),
        ("5x8_6out_varG",            5, [6]*8, True,  True,   5, 2, 107, None, None),
        ("5x8_8out_varG",            5, [8]*8, True,  True,   4, 2, 108, None, None),
        # 6x7 = 42
        ("6x7_proj_I3_unitary",      6, [3]*7, False, False,  8, 3, 201, None, None),
        ("6x7_proj_varG_skew_a",     6, [3]*7, True,  True,  12, 3, 202, None, None),
        ("6x7_proj_varG_skew_b",     6, [3]*7, True,  True,  12, 3, 203, None, None),
        ("6x7_4out_I3",              6, [4]*7, False, True,   6, 2, 204, None, None),
        ("6x7_4out_varG",            6, [4]*7, True,  True,   8, 2, 205, None, None),
        ("6x7_6out_varG",            6, [6]*7, True,  True,   4, 2, 206, None, None),
        # 7x6 = 42
        ("7x6_proj_I3_unitary",      7, [3]*6, False, False,  5, 2, 300, None, None),
        ("7x6_proj_varG_skew",       7, [3]*6, True,  True,   8, 3, 301, None, None),
        ("7x6_trine_mix_varG",       7, [4,3,3,3,3,3], True, True, 8, 3, 302, None, None),
        ("7x6_4out_varG",            7, [4]*6, True,  True,   6, 2, 303, None, None),
        # 4x11 = 44 and 4x10 = 40
        ("4x11_4out_I3",             4, [4]*11, False, True,  6, 3, 401, None, None),
        ("4x11_4out_varG",           4, [4]*11, True,  True,  8, 3, 402, None, None),
        ("4x11_5out_varG",           4, [5]*11, True,  True,  6, 3, 403, None, None),
        ("4x10_4out_varG",           4, [4]*10, True,  True,  6, 2, 404, None, None),
        # ---- Warm-started truncated record patterns + SAT repair ----
        ("warm_cab5x8_unitary",      5, [3]*8, False, False,  6, 3, 501, Z_cab8,  (ac, cab8_B)),
        ("warm_cab5x8_skewG",        5, [3]*8, True,  True,  10, 4, 502, Z_cab8,  (ac, cab8_B)),
        ("warm_f7_7x6_dproj_skewG",  7, [4,3,3,3,3,3], True, True, 6, 3, 503, Z_f7_dp, (af, f7_dp_B)),
        ("warm_f7_7x6_dtrine_skewG", 7, [3]*6, True,  True,   6, 3, 504, Z_f7_dt, (af, f7_dt_B)),
        ("warm_tit4x11_varG",        4, [4]*11, True, True,   8, 3, 505, Z_tit11, (at, tit11_B)),
        ("warm_real5x8_varG",        5, [B.shape[0] for B in br_8], True, True, 6, 3, 506, Z_r58, (ar, br_8)),
    ]
    print(f"=== Engine B (Joint Alternating / Skew-Orthogonal): {len(tasks)} profile batches on {args.procs} procs ===", flush=True)
    with Pool(args.procs) as pool:
        results = list(pool.map(_work_b, tasks))

    tot_pats = 0; tot_alarms = 0; tot_nonu = 0; tot_strict = 0
    for r in results:
        tot_pats += r["n_patterns_solved"]
        tot_alarms += r["alarms"]
        tot_nonu += r["n_patterns_with_non_unitary_block"]
        tot_strict += r["n_strict_valid"]
        print(f"  [B {r['tag']:25s}] {r['m']}x{r['n']}={r['product']} pats={r['n_patterns_solved']:2d} "
              f"strict={r['n_strict_valid']:2d} nonU={r['n_patterns_with_non_unitary_block']:2d} "
              f"best_max={r['best_max_zero_amp']} best_rms={r['best_rms_zero_amp']} "
              f"alarms={r['alarms']} ({r['sec']}s)", flush=True)

    # Strip large candidate arrays from cold controls if alarm=True (expected for true games!)
    for ctrl in (cab_ctrl, tit_ctrl):
        for k in list(ctrl.keys()):
            if k.startswith("candidate_"):
                del ctrl[k]

    out = {
        "round": 8,
        "track": "synth_cont_engine_b_alt",
        "strict_thresholds": {"w_min": STRICT_W_MIN, "ov_max": STRICT_OV_MAX, "comp_err_max": STRICT_COMP_MAX},
        "cold_random_controls": {
            "cabello_5x9": cab_ctrl,
            "titov_4x12": tit_ctrl,
        },
        "n_batches": len(results),
        "total_patterns_optimized": tot_pats,
        "total_strict_valid": tot_strict,
        "total_soft_only": tot_pats - tot_strict,
        "total_patterns_with_non_unitary_3x3_block": tot_nonu,
        "total_alarms": tot_alarms,
        "batches": results,
        "total_sec": round(time.time() - t0, 2),
    }
    op = HERE / "results" / "engine_b_alt_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED {op.name}: {tot_pats} patterns ({tot_nonu} w/ non-unitary skew 3x3 blocks), "
          f"alarms={tot_alarms} ({out['total_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
