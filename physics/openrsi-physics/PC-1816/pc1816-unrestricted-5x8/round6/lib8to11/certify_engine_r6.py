#!/usr/bin/env python3
"""Upgraded Round 6 exact Z[sqrt(-3)] all-state certifier engine.

Key upgrades over Round 5 (`round5/lib8to11/`, imported read-only):
1. Adaptive separation against full/sampled W(MC) without premature `max_sep=8` cutoff,
   maintaining a shared global `word_cuts` pool (ID-indexed so adding cuts never shifts
   existing cut references or `sym_cuts`).
2. Local fixed-state refutation seeding (`find_clique` + `RK.refute_kpart` + optional
   `run_cg_rigorous` LP-dual support) at verified Chebyshev center `G_c in W(MC)`.
3. Maximal nonnegative generator mask expansion (`expand_mask_z9`) + fast witness-state
   `FastCone` pre-filtering + dual-prune caching.
4. Recursive exact tautological G-space halfspace splitting `["G", L_z9, left, right]`
   (Tr(L G) >= 0 on left, Tr(-L G) >= 0 on right, nonzero `L_z9 in Z^9`) using
   witness bisection `(G_sat - G_c)` or widest-direction HiGHS LP bisection, with
   automatic collapse when either child does not depend on the split cut!
5. Built-in `< 45` candidate alarm if any verified `G_c in W(MC)` resists clique,
   K-partition refutation, AND rigorous Farley CG.
"""
import math
import os
import sys
import time

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
import scipy.optimize as opt
import scipy.sparse as sp

R6 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R6))
R5 = os.path.join(ROOT, "round5", "lib8to11")
R4 = os.path.join(ROOT, "round4", "lib8to11")
for _p in (R5, R4):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_e57_worker as W  # noqa: E402
import sweep_e57_tier23_fast as T23  # noqa: E402

SQRT3 = math.sqrt(3.0)
Z9_DIV = np.array([1.0, 1.0, 1.0, 1.0, SQRT3, 1.0, SQRT3, 1.0, SQRT3], dtype=float)
S2 = math.sqrt(2.0)

# Precompute 6x6 real symmetric triangle index for 3x3 Hermitian PSD encoding in Clarabel
_TRI6 = [(r, c) for c in range(6) for r in range(c + 1)]
_H9_TO_TRI6 = np.zeros((9, 21), dtype=float)
for _k in range(9):
    _v = np.zeros(9); _v[_k] = 1.0
    _R = np.array([[_v[0], _v[3], _v[5]], [_v[3], _v[1], _v[7]], [_v[5], _v[7], _v[2]]])
    _I = np.array([[0.0, _v[4], _v[6]], [-_v[4], 0.0, _v[8]], [-_v[6], -_v[8], 0.0]])
    _B = np.block([[_R, -_I], [_I, _R]])
    for _ti, (_ri, _ci) in enumerate(_TRI6):
        _H9_TO_TRI6[_k, _ti] = _B[_ri, _ci] * (1.0 if _ri == _ci else S2)

# 16 unit traceless probe directions in R^9 (hvec9 inner product via DW9) for width measurement
_WIDTH_DIRS = []
for _d in [
    [1, -1, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, -1, 0, 0, 0, 0, 0, 0],
    [0, 1, -1, 0, 0, 0, 0, 0, 0],
    [2, -1, -1, 0, 0, 0, 0, 0, 0],
    [-1, 2, -1, 0, 0, 0, 0, 0, 0],
    [-1, -1, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 1, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 1, 0, 1, 0, 1],
    [0, 0, 0, 1, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, -1],
]:
    _a = np.array(_d, dtype=float)
    _WIDTH_DIRS.append(_a / np.linalg.norm(_a))


def build_tight_W_cuts_r6(G57, settings_grays, MC, w_budget=5.5, max_cuts=96,
                          max_active=140, n_rand_harvest=14, seed=2026):
    """Dual-pruned shared-active-set W(MC) support solver.
    Drops zero-dual slack words after every sweep across 18 canonical directions
    so `active` never saturates with dead words even on nw=6,561, converging to
    the exact tightest ~35-85 binding facet words of curved W(MC)!
    Returns (empty_W_cert_or_None, cuts, binding_wis, ref_G, max_span).
    """
    t0 = time.time()
    dl = t0 + w_budget
    dirs = [
        np.diag([1.0, -1.0, 0.0]), np.diag([-1.0, 1.0, 0.0]),
        np.diag([1.0, 0.0, -1.0]), np.diag([-1.0, 0.0, 1.0]),
        np.diag([0.0, 1.0, -1.0]), np.diag([0.0, -1.0, 1.0]),
    ]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        Mr = np.zeros((3, 3), dtype=complex); Mr[i, j] = Mr[j, i] = 1.0
        Mi = np.zeros((3, 3), dtype=complex); Mi[i, j] = 1j; Mi[j, i] = -1j
        dirs.extend([Mr, -Mr, Mi, -Mi])
    dvs_base = [-(C.DW9 * E.hvec9(D)) for D in dirs]
    rng = np.random.default_rng(seed)

    nw = MC.nw
    # Group by rset popcount and SHUFFLE within each tie group so lexicographic runs
    # (e.g. w[0]==0 for words 0..2186 when nw=6561!) NEVER blind early rounds!
    by_pc = {}
    for i in range(nw):
        by_pc.setdefault(MC.rset_masks[i].bit_count(), []).append(i)
    ord_s = []
    for pc in sorted(by_pc):
        grp = by_pc[pc]
        rng.shuffle(grp)
        ord_s.extend(grp)
    active = list(ord_s[:min(28, nw)])
    aset = set(active)

    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 180
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10

    ref_G = None
    scan_off = 0
    vals_d = [1.0] * len(dvs_base)
    ever_binding = set()
    last_binding = list(active)
    all_cuts_raw = []
    seen_cut_k = set()

    for rnd in range(28):
        if time.time() > dl:
            break
        wgr = [[MC._l2g[r] for r in range(MC.nr) if (MC.rset_masks[wi] >> r) & 1] for wi in active]
        P, A, bvec, cones, wrow0, nvar = C._build_W_socp(G57, wgr)
        na = len(active)
        dual_max = np.zeros(na, dtype=float)
        added_wis = []
        added_set = set()
        # Add 4 rotating random directions after round 2 to expose diagonal 8D corners!
        dvs = list(dvs_base)
        if rnd >= 2:
            for _ in range(4):
                Rm = E.hmat9(rng.normal(size=9))
                Rm -= np.trace(Rm) / 3.0 * np.eye(3)
                nrm = float(np.linalg.norm(Rm, "fro"))
                if nrm > 1e-9:
                    dvs.append(-(C.DW9 * E.hvec9(Rm / nrm)))
        per_dir_cap = nw if nw <= 600 else (180 if rnd < 3 else (360 if rnd < 6 else (750 if rnd < 10 else (1600 if rnd < 14 else nw))))
        per_dir_add = 2 if rnd < 4 else 1
        di_done = 0
        for di, dv in enumerate(dvs):
            if time.time() > dl:
                break
            q = np.zeros(nvar); q[:9] = dv
            sol = clarabel.DefaultSolver(P, q, A, bvec, cones, st).solve()
            status = str(sol.status).split(".")[-1]
            if status in C.INFEAS:
                cw, _, _ = C.certify_empty_W(G57, settings_grays, MC, max_rounds=4, init_words=active)
                if cw is not None:
                    return cw, [], active, None, 0.0
                return None, [], active, None, 0.0
            if status not in C.SOLVED:
                continue
            di_done += 1
            if di < len(vals_d):
                vals_d[di] = float(-sol.obj_val)
            z = np.array(sol.z[wrow0:wrow0 + 9 * na]).reshape(na, 9)
            zn = np.linalg.norm(z, axis=1)
            dual_max = np.maximum(dual_max, zn)
            G = E.hmat9(np.array(sol.x[:9]))
            cone = E.FastCone(MC, G=G, tol=1e-9, force_complex=True)
            found = 0
            for off in range(min(nw, per_dir_cap)):
                wi = ord_s[(scan_off + off) % nw]
                if wi not in aset and wi not in added_set and not cone.in_K(MC.rset_masks[wi]):
                    added_wis.append(wi); added_set.add(wi); found += 1
                    if found >= per_dir_add:
                        scan_off = (scan_off + off + 1) % nw
                        break
            else:
                scan_off = (scan_off + min(nw, per_dir_cap)) % nw
                if ref_G is None and per_dir_cap >= nw:
                    ref_G = G
        # ONLY prune slack words when ALL 18 base directions finished (never drop words on partial timeout!)
        if di_done >= len(dvs_base):
            kept = [active[qi] for qi in range(na) if dual_max[qi] > 2e-4]
            for wi in kept:
                ever_binding.add(wi)
            if kept:
                last_binding = list(kept)
            if not added_wis and per_dir_cap >= nw:
                active = kept if kept else active
                break
        else:
            # Partial round due to deadline: keep all previous binding + any seen active + new violators
            kept = list(dict.fromkeys(last_binding + [active[qi] for qi in range(na) if dual_max[qi] > 2e-4]))
            active = list(dict.fromkeys(kept + added_wis))[:max_active]
            break
        if len(kept) + len(added_wis) > max_active:
            order_k = sorted(range(na), key=lambda qi: -dual_max[qi])
            keep_n = max(24, max_active - min(36, len(added_wis)))
            kept = [active[qi] for qi in order_k[:keep_n] if dual_max[qi] > 1e-5]
            added_wis = added_wis[:max_active - len(kept)]
        active = list(dict.fromkeys(kept + added_wis))
        if len(active) < min(12, nw):
            active = list(dict.fromkeys(active + ord_s[:min(16, nw)]))
        aset = set(active)

    # Harvest exact Z[sqrt(-3)]^9 cuts on the converged tight binding set!
    harv_act = list(dict.fromkeys(last_binding + active))[:max_active]
    cuts_raw = C.harvest_W_cuts_z9(G57, settings_grays, MC, harv_act, n_rand=n_rand_harvest, seed=seed)
    if len(cuts_raw) >= 4:
        pairs = C.combine_cuts_to_pd([c[1] for c in cuts_raw],
                                     scales=(256, 4096, 65536, 1048576, 16777216, 268435456))
        if pairs is not None:
            return {"type": "empty_W",
                    "cuts": [[cuts_raw[j][0], [cj * x for x in cuts_raw[j][1]]] for j, cj in pairs]}, [], harv_act, None, 0.0
    cuts = W.prune_cuts_lp_binding(cuts_raw, max_cuts=max_cuts)
    max_span = max((abs(v) for v in vals_d), default=1.0)
    # Return tightest binding words first so ctx.w_act stays super compact and razor-sharp!
    bind_out = list(dict.fromkeys(last_binding + [w for w in active if w in ever_binding]))
    return None, cuts, bind_out, ref_G, max_span


def make_bisect_L_z9(G_neg, G_pos):
    """Build a compact exact nonzero integer 9-vector L_z9 such that:
    Tr(L G_pos) > 0 (left branch: +L) and Tr(L G_neg) < 0 (right branch: -L),
    passing close to the midpoint 0.5*(G_neg + G_pos).
    """
    vn = E.hvec9((G_neg + G_neg.conj().T) * 0.5)
    vp = E.hvec9((G_pos + G_pos.conj().T) * 0.5)
    diff = vp - vn
    nrm = float(np.linalg.norm(diff))
    if nrm < 1e-11:
        return None
    d_unit = diff / nrm
    # Note: Tr(H G) = sum_k DW9[k] * hi_to_float9(H)[k] * hvec9(G)[k]
    # To make Tr(H (G_pos - G_neg)) = ||G_pos - G_neg||_F^2 > 0, choose H ~ (G_pos - G_neg)!
    # So hi_to_float9(H) ~ d_unit => hi[k] ~ S * d_unit[k] / Z9_DIV[k]
    vm = 0.5 * (vn + vp)
    for S in (24, 64, 192, 512, 2048, 8192, 65536, 524288):
        L = [int(round(S * float(d_unit[k]) / float(Z9_DIV[k]))) for k in range(9)]
        if not any(L):
            continue
        hf = C.DW9 * C.hi_to_float9(L)
        mid_v = float(np.dot(hf, vm))
        # Shift diagonal by c0 = -round(mid_v) (since Tr(G) = 1 -> Tr((L + c0 I) G) = Tr(L G) + c0)
        c0 = -int(round(mid_v))
        L[0] += c0; L[1] += c0; L[2] += c0
        if not any(L):
            continue
        hf2 = C.DW9 * C.hi_to_float9(L)
        vp_val = float(np.dot(hf2, vp))
        vn_val = float(np.dot(hf2, vn))
        if vp_val > 1e-9 and vn_val < -1e-9:
            g = 0
            for x in L:
                g = math.gcd(g, abs(x))
            if g > 1:
                L = [x // g for x in L]
            return L
    return None


def chebyshev_center_box(cut_his):
    """Solve tiny 10-var SDP: maximize t s.t. Tr(G)=1, G - t I >= 0,
    and (Tr(H_j G) / ||DW9 * H_j||) >= t for all H_j in cut_his.
    Returns (status_str, t_val, G_3x3_or_None).
    """
    nc = len(cut_his)
    nvar = 10  # x[0..8] = hvec9(G), x[9] = t
    rows, cols, vals, b = [], [], [], []
    # Tr(G) = 1
    for i in range(3):
        rows.append(0); cols.append(i); vals.append(1.0)
    b.append(1.0)
    r = 1
    cones = [clarabel.ZeroConeT(1)]
    # Cuts: -(cf . x) + t + s = 0, s >= 0
    if nc > 0:
        raw = np.array([C.DW9 * C.hi_to_float9(h) for h in cut_his], dtype=float)
        sc = np.maximum(np.linalg.norm(raw, axis=1), 1.0)
        cf = raw / sc[:, None]
        for j in range(nc):
            for k in range(9):
                v = float(cf[j, k])
                if v != 0.0:
                    rows.append(r + j); cols.append(k); vals.append(-v)
            rows.append(r + j); cols.append(9); vals.append(1.0)
            b.append(0.0)
        r += nc
        cones.append(clarabel.NonnegativeConeT(nc))
    # G - t I in PSD(3) via 6x6 real sym block: -tri6(G) + t * tri6(I) + s = 0
    Itri = _H9_TO_TRI6[0] + _H9_TO_TRI6[1] + _H9_TO_TRI6[2]
    for ti in range(21):
        for k in range(9):
            v = float(_H9_TO_TRI6[k, ti])
            if v != 0.0:
                rows.append(r + ti); cols.append(k); vals.append(-v)
        iv = float(Itri[ti])
        if iv != 0.0:
            rows.append(r + ti); cols.append(9); vals.append(iv)
        b.append(0.0)
    r += 21
    cones.append(clarabel.PSDTriangleConeT(6))
    q = np.zeros(nvar); q[9] = -1.0
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 120
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((nvar, nvar)), q,
        sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
        np.array(b), cones, st
    ).solve()
    ss = str(sol.status).split(".")[-1]
    if ss in C.SOLVED:
        tval = float(sol.x[9])
        G = E.hmat9(np.array(sol.x[:9]))
        G = (G + G.conj().T) * 0.5
        return ("ok" if tval >= -1e-9 else "infeas"), tval, G
    if ss in C.INFEAS:
        return "infeas", -1.0, None
    return "err", 0.0, None


def widest_pair_in_box(cut_his):
    """Fast HiGHS LP heuristic over 16 directions to find the widest span (G_min, G_max)
    in the linear relaxation {Tr G = 1, G_ii >= 0, |Re/Im G_ij| <= 0.5, Tr(H_j G) >= 0}.
    Returns (span, G_min, G_max) or (0.0, None, None).
    """
    if cut_his:
        raw = np.array([C.DW9 * C.hi_to_float9(h) for h in cut_his], dtype=float)
        sc = np.maximum(np.linalg.norm(raw, axis=1), 1.0)
        A_ub = -(raw / sc[:, None])
        b_ub = np.zeros(len(cut_his), dtype=float)
    else:
        A_ub = None; b_ub = None
    A_eq = np.array([[1, 1, 1, 0, 0, 0, 0, 0, 0]], dtype=float)
    b_eq = np.array([1.0], dtype=float)
    bounds = [(0, 1), (0, 1), (0, 1), (-0.5, 0.5), (-0.5, 0.5), (-0.5, 0.5), (-0.5, 0.5), (-0.5, 0.5), (-0.5, 0.5)]
    best_span = -1.0; best_pair = (None, None)
    for d in _WIDTH_DIRS:
        r_lo = opt.linprog(d, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if not r_lo.success:
            return 0.0, None, None
        r_hi = opt.linprog(-d, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if not r_hi.success:
            continue
        spn = float(-r_hi.fun - r_lo.fun)
        if spn > best_span:
            best_span = spn
            best_pair = (E.hmat9(r_lo.x), E.hmat9(r_hi.x))
    return max(0.0, best_span), best_pair[0], best_pair[1]


def expand_mask_z9(G57, used_rays, loc_lines, hi, base_mk):
    """Expand generator bitmask `base_mk` to the MAXIMAL nonnegative mask for exact H `hi`
    (every local line with <l, H> >= 0 and every local plane with H|_p >= 0).
    Guaranteed superset of `base_mk` whenever `hi` is valid on `base_mk`."""
    nl = len(loc_lines)
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = hi
    out = base_mk
    for li, gi in enumerate(loc_lines):
        if (out >> li) & 1:
            continue
        q = G57.lines_q9[gi]
        if (q[0]*h0 + q[1]*h1 + q[2]*h2 + q[3]*h3 + q[4]*h4
                + q[5]*h5 + q[6]*h6 + q[7]*h7 + q[8]*h8) >= 0:
            out |= 1 << li
    for pi, ri in enumerate(used_rays):
        bit = nl + pi
        if (out >> bit) & 1:
            continue
        if C.psd_plane_fast(G57.plane_info[ri], hi):
            out |= 1 << bit
    return out


class SharedOrbitContext:
    """Shared geometry, global word-cut pool, stabilizer Voronoi cuts, and
    dual-prune registration across all G-split subboxes of one orbit."""

    def __init__(self, G57, sgr, MC, used, loc_lines, init_cuts, raw_scuts, K):
        self.G57 = G57
        self.sgr = sgr
        self.MC = MC
        self.used = list(used)
        self.nr = len(used)
        self.loc_lines = list(loc_lines)
        self.nl = len(loc_lines)
        self.K = K
        self.eligs = [MC.elig_word(i) for i in range(MC.nw)]
        self.Lvec = [G57.lines_h9[gi] for gi in self.loc_lines]
        self.Pmat = [G57.Pmat9[ri] for ri in self.used]

        # Active curved-W SOCP word indices (grown lazily on violating G* — ZERO tangent zig-zag!)
        self.w_act = []
        self._w_act_set = set()
        # Global exact curve-W certified prune cache:
        #   global_curved_prunes: key -> pnd
        #   global_subset_prunes: list of (expanded_masks_list, pnd) valid for g_stack=() (1us match!)
        self.global_curved_prunes = {}
        self.global_subset_prunes = []
        # Compact list of word_cut indices passed into fast solve_tuple_in_box (<= 130 so ~0.6ms/solve!)
        self.solver_wcut_ids = []
        self._solver_wcut_set = set()
        # Global word cuts: list of [word_list, hi_9], deduplicated by tuple(hi)
        self.word_cuts = []
        self._wcut_seen = {}  # tuple(hi) -> idx in self.word_cuts
        self._wcut_f = []  # normalized DW9 * hi_to_float9 row cache
        self.hot_words = []
        self._hot_set = set()
        for w, hi in init_cuts:
            cid, _ = self.add_word_cut(w, hi, add_to_solver=True)
        # Fixed stabilizer Voronoi cuts: list of [g_idx, div, hi_9]
        self.raw_scuts = list(raw_scuts)
        self._scut_f = []
        for s in self.raw_scuts:
            rw = C.DW9 * C.hi_to_float9(s[2])
            self._scut_f.append((rw, max(float(np.linalg.norm(rw)), 1.0)))
        # Smallest rayset order, SHUFFLED within each popcount bucket so partial scans cover all bases!
        _rng_s = np.random.default_rng(1337 + MC.nw)
        _bpc = {}
        for _i in range(MC.nw):
            _bpc.setdefault(MC.rset_masks[_i].bit_count(), []).append(_i)
        self.small_order = []
        for _pc in sorted(_bpc):
            _g = _bpc[_pc]
            _rng_s.shuffle(_g)
            self.small_order.extend(_g)
        self._scan_pos = 0
        # Known genuine feasible states G in W(MC) (for fast feasible pre-filtering!)
        self.w_witnesses = []  # list of (hvec9_arr, FastCone)
        # Active word index pool for proof["words"]
        self.word_list = []    # list of MC word indices
        self._wi_to_pid = {}
        # Raw registered prunes before final compaction:
        # list of (masks_list, Hs_list, raw_cp_list) where raw_cp_list has (("w"|"s", idx), coeff)
        self.raw_prunes = []
        self._prune_dedup = {}
        self.empty_pid = None
        # Global subset-cache of cut-independent / ancestor-valid prunes: mask_tuple -> None
        self.sep_total = 0
        self.nsolve_total = 0
        self.alarm_G = None

        # Hard-word ordering WITH random tie-breaking so lexicographic blocks (e.g. w[0]==0
        # for 2187 consecutive words on nw=6561!) NEVER starve candidate pools!
        ax_mask = 0
        for li, gri in enumerate(self.used):
            if sum(1 for c in G57.rays_z[gri] if c != C.ZERO) == 1:
                ax_mask |= 1 << li
        _tie = _rng_s.random(MC.nw)
        self.hard_order = sorted(
            range(MC.nw),
            key=lambda i: ((MC.rset_masks[i] & ax_mask).bit_count(),
                           self.eligs[i].bit_count(),
                           MC.rset_masks[i].bit_count(),
                           float(_tie[i])),
        )
        # Precompute cached _mask_lists
        self._ml_cache = {}
        self.st = clarabel.DefaultSettings()
        self.st.verbose = False
        self.st.max_iter = 200
        self.st.tol_gap_abs = 1e-10
        self.st.tol_gap_rel = 1e-10
        self.st.tol_feas = 1e-10

    def add_word_cut(self, w, hi, mc_wi=None, add_to_solver=False):
        """Return (cut_idx, is_new)."""
        k = tuple(hi)
        if k in self._wcut_seen:
            idx = self._wcut_seen[k]
            if add_to_solver and idx not in self._solver_wcut_set and len(self.solver_wcut_ids) < 135:
                self._solver_wcut_set.add(idx); self.solver_wcut_ids.append(idx)
            return idx, False
        idx = len(self.word_cuts)
        self._wcut_seen[k] = idx
        self.word_cuts.append([list(w), list(hi)])
        rw = C.DW9 * C.hi_to_float9(hi)
        self._wcut_f.append((rw, max(float(np.linalg.norm(rw)), 1.0)))
        if add_to_solver and len(self.solver_wcut_ids) < 135:
            self._solver_wcut_set.add(idx); self.solver_wcut_ids.append(idx)
        if mc_wi is not None:
            if mc_wi not in self._hot_set:
                self._hot_set.add(mc_wi)
                self.hot_words.append(mc_wi)
            self.add_w_act(mc_wi)
        return idx, True

    def add_w_act(self, wi):
        if wi not in self._w_act_set:
            self._w_act_set.add(wi)
            self.w_act.append(wi)
            return True
        return False

    def match_cached_subset(self, bins, box_subset_prunes=()):
        """1-microsecond check whether `bins` is already refuted by any cached expanded-mask prune."""
        nb = len(bins)
        for pms, pnd in self.global_subset_prunes:
            k = len(pms)
            if k == 1:
                pm = pms[0]
                if any((b & ~pm) == 0 for b in bins):
                    return pnd
            elif k <= nb and _match_sub(pms, bins):
                return pnd
        for pms, pnd in box_subset_prunes:
            k = len(pms)
            if k == 1:
                pm = pms[0]
                if any((b & ~pm) == 0 for b in bins):
                    return pnd
            elif k <= nb and _match_sub(pms, bins):
                return pnd
        return None

    def add_hot_words(self, wis, max_seed_act=64):
        for wi in wis:
            if wi not in self._hot_set:
                self._hot_set.add(wi)
                self.hot_words.append(wi)
            if len(self.w_act) < max_seed_act:
                self.add_w_act(wi)

    def _round_plane_bump(self, hv_n, S, grays, g_lines=()):
        """Round normalized float9 `hv_n` at scale `S` with exact minimum diagonal bump
        making it nonnegative on `g_lines` and PSD on all planes in `grays`."""
        G57 = self.G57
        hi = [int(round(S * float(hv_n[t]) / float(Z9_DIV[t]))) for t in range(9)]
        bump = 0
        if g_lines:
            h0, h1, h2, h3, h4, h5, h6, h7, h8 = hi
            for gi in g_lines:
                q = G57.lines_q9[gi]
                val = (q[0]*h0 + q[1]*h1 + q[2]*h2 + q[3]*h3 + q[4]*h4
                       + q[5]*h5 + q[6]*h6 + q[7]*h7 + q[8]*h8)
                if val < 0:
                    den = q[0] + q[1] + q[2]
                    bn = (-val + den - 1) // den
                    if bn > bump:
                        bump = bn
            if bump:
                hi[0] += bump; hi[1] += bump; hi[2] += bump
        if grays:
            def _pok(h):
                return all(C.psd_plane_fast(G57.plane_info[ri], h) for ri in grays)
            if not _pok(hi):
                lo, hb = 0, max(8, bump + 8)
                while not _pok([hi[0]+hb, hi[1]+hb, hi[2]+hb] + hi[3:]):
                    hb *= 2
                    if hb > S * 8:
                        return None
                while lo + 1 < hb:
                    mid = (lo + hb) // 2
                    if _pok([hi[0]+mid, hi[1]+mid, hi[2]+mid] + hi[3:]):
                        hb = mid
                    else:
                        lo = mid
                hi = [hi[0]+hb, hi[1]+hb, hi[2]+hb] + hi[3:]
        return hi

    def joint_certify_bins_curved_W(self, bins, g_stack, max_rounds=6, max_w_act=145,
                                    expand_masks=True, need_cert=True, fast_scan=360,
                                    deadline=None):
        """Solve DIRECTLY over the curved spectrahedron intersection:
          G in (cap_r C(bins[r])) cap (cap_{w in w_act} K(w)) cap Voronoi cap g_stack.
        Eliminates 100% of Kelley tangent-plane zig-zagging!
        When need_cert=False (~25-35ms), skips integer rounding until Phase B wins!
        Returns:
          (False, None, exact_P_node_or_None, n_new_cuts, out_masks_or_None) if INFEASIBLE
          (True, G_in_W, None, 0, None)                                       if FEASIBLE
          (None, last_G, None, 0, None)                                       if cap/deadline/round fail.
        """
        G57 = self.G57; MC = self.MC
        d, sd = 9, 4
        key = tuple(sorted(bins))
        if not g_stack and key in self.global_curved_prunes:
            pnd_c = self.global_curved_prunes[key]
            if (not need_cert) or pnd_c is not None:
                return False, None, pnd_c, 0, None
        k = len(key)
        bin_ls, bin_ps = [], []
        tot_l = tot_p = 0
        for mk in key:
            ls, ps = self.mask_lists(mk)
            bin_ls.append(ls); bin_ps.append(ps)
            tot_l += len(ls); tot_p += len(ps)

        # Extra linear cuts: ALL Voronoi sym_cuts + ALL g_stack cuts
        ext_tags = [("s", i) for i in range(len(self.raw_scuts))] + [("g", i) for i in range(len(g_stack))]
        ext_his = [s[2] for s in self.raw_scuts] + [list(g) for g in g_stack]
        nc = len(ext_his)
        if nc > 0:
            eraw = np.array([C.DW9 * C.hi_to_float9(h) for h in ext_his], dtype=float)
            esc = np.maximum(np.linalg.norm(eraw, axis=1), 1.0)
            ecf = eraw / esc[:, None]
        else:
            esc = np.ones(0, dtype=float); ecf = np.zeros((0, 9), dtype=float)

        last_G = None
        for rnd in range(max_rounds):
            if deadline is not None and time.time() > deadline:
                return None, last_G, None, 0, None
            wa = list(self.w_act)
            nw_a = len(wa)
            w_grays = [[MC._l2g[r] for r in range(MC.nr) if (MC.rset_masks[wi] >> r) & 1] for wi in wa]
            tot_wp = sum(len(gs) for gs in w_grays)
            nvar = d + tot_l + sd * (tot_p + tot_wp)
            rows, cols, vals, b = [], [], [], []
            r = 0
            for i in range(3):
                rows.append(r); cols.append(i); vals.append(1.0)
            b.append(1.0); r += 1
            brow0 = r
            l_off = d; p_off = d + tot_l
            for bi in range(k):
                for li in bin_ls[bi]:
                    lv = self.Lvec[li]
                    for i in range(d):
                        v = float(lv[i])
                        if v != 0.0:
                            rows.append(r + i); cols.append(l_off); vals.append(v)
                    l_off += 1
                for pi in bin_ps[bi]:
                    Pm = self.Pmat[pi]; ni, nj = np.nonzero(Pm)
                    for ii, jj in zip(ni, nj):
                        rows.append(r + int(ii)); cols.append(p_off + int(jj)); vals.append(float(Pm[ii, jj]))
                    p_off += sd
                for i in range(d):
                    rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
                r += d
            wrow0 = r
            for gs in w_grays:
                for gri in gs:
                    Pm = G57.Pmat9[gri]; ni, nj = np.nonzero(Pm)
                    for ii, jj in zip(ni, nj):
                        rows.append(r + int(ii)); cols.append(p_off + int(jj)); vals.append(float(Pm[ii, jj]))
                    p_off += sd
                for i in range(d):
                    rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
                r += d
            cones = [clarabel.ZeroConeT(r)]
            crow0 = r
            if nc > 0:
                for j in range(nc):
                    for i in range(d):
                        v = float(ecf[j, i])
                        if v != 0.0:
                            rows.append(r + j); cols.append(i); vals.append(-v)
                    b.append(0.0)
                r += nc; cones.append(clarabel.NonnegativeConeT(nc))
            if tot_l > 0:
                for li in range(tot_l):
                    rows.append(r + li); cols.append(d + li); vals.append(-1.0); b.append(0.0)
                r += tot_l; cones.append(clarabel.NonnegativeConeT(tot_l))
            po = d + tot_l
            for _ in range(tot_p + tot_wp):
                for jj in range(sd):
                    rows.append(r + jj); cols.append(po + jj); vals.append(-1.0); b.append(0.0)
                po += sd; r += sd; cones.append(clarabel.SecondOrderConeT(sd))

            self.nsolve_total += 1
            sol = clarabel.DefaultSolver(
                sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
                sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
                np.array(b), cones, self.st
            ).solve()
            ss = str(sol.status).split(".")[-1]
            if ss in C.SOLVED:
                G = E.hmat9(np.array(sol.x[:d]))
                G = (G + G.conj().T) * 0.5
                last_G = G
                if fast_scan == 0:
                    return True, G, None, 0, None
                gv_chk = E.hvec9(G)
                for old_hv, _ in self.w_witnesses:
                    if float(np.linalg.norm(gv_chk - old_hv)) < 1e-4:
                        return True, G, None, 0, None
                if len(self.w_act) >= max_w_act:
                    return None, G, None, 0, None
                cone = E.FastCone(MC, G=G, tol=1e-9, force_complex=True)
                nw = MC.nw
                if fast_scan is None or nw <= fast_scan:
                    scan_list = self.small_order
                else:
                    p0 = self._scan_pos % nw
                    scan_list = (self.small_order[p0:p0 + fast_scan] if p0 + fast_scan <= nw
                                 else self.small_order[p0:] + self.small_order[:(p0 + fast_scan) - nw])
                    self._scan_pos = (p0 + fast_scan) % nw
                wa_add = 0
                for wi in scan_list:
                    if wi not in self._w_act_set and not cone.in_K(MC.rset_masks[wi]):
                        self.add_w_act(wi); wa_add += 1
                        if wa_add >= 4 or len(self.w_act) >= max_w_act:
                            break
                if wa_add == 0:
                    return True, G, None, 0, None
                continue
            if ss not in C.INFEAS:
                return None, last_G, None, 0, None
            if not need_cert:
                if not g_stack and key not in self.global_curved_prunes:
                    self.global_curved_prunes[key] = None
                return False, None, None, 0, None

            # Extract & jointly round EXACT Farkas dual (H_bins, H_words, c_ext)!
            zb = np.array(sol.z[brow0:brow0 + d * k]).reshape(k, d)
            zw = np.array(sol.z[wrow0:wrow0 + d * nw_a]).reshape(nw_a, d) if nw_a > 0 else np.zeros((0, d))
            zc_raw = (np.maximum(0.0, np.array(sol.z[crow0:crow0 + nc])) / esc) if nc > 0 else np.zeros(0)
            Hbs = [zb[bi] / C.DW9 for bi in range(k)]
            Hws = [zw[qi] / C.DW9 for qi in range(nw_a)]
            csum = np.zeros(9, dtype=float)
            for j in range(nc):
                if zc_raw[j] > 0:
                    csum += zc_raw[j] * C.hi_to_float9(ext_his[j])
            tot_f = sum(Hbs, np.zeros(9)) + sum(Hws, np.zeros(9)) + csum
            ev_p = float(np.linalg.eigvalsh(E.hmat9(-tot_f))[0])
            ev_n = float(np.linalg.eigvalsh(E.hmat9(tot_f))[0])
            if ev_n > ev_p:
                Hbs = [-h for h in Hbs]
                Hws = [-h for h in Hws]
                zc_raw = (np.maximum(0.0, -np.array(sol.z[crow0:crow0 + nc])) / esc) if nc > 0 else np.zeros(0)

            h_norm = max(
                max((float(np.linalg.norm(h)) for h in Hbs), default=0.0),
                max((float(np.linalg.norm(h)) for h in Hws), default=0.0),
                float(np.max(zc_raw * np.array([max(1.0, float(np.linalg.norm(C.hi_to_float9(hh)))) for hh in ext_his]))) if nc > 0 else 0.0,
                1e-30,
            )
            Hbs_n = [h / h_norm for h in Hbs]
            Hws_n = [h / h_norm for h in Hws]
            zc_n = zc_raw / h_norm
            # Try sparser word-cut thresholds first to keep proof["cuts"] compact!
            act_b = [bi for bi in range(k) if float(np.linalg.norm(Hbs_n[bi])) > 1e-7]
            w_norms = [float(np.linalg.norm(Hws_n[qi])) for qi in range(nw_a)]
            for thr_w in (2e-2, 5e-3, 5e-4, 1e-8):
                act_q = sorted((qi for qi in range(nw_a) if w_norms[qi] > thr_w), key=lambda qi: -w_norms[qi])
                for S in (1 << 8, 1 << 10, 1 << 12, 1 << 15, 1 << 18, 1 << 22, 1 << 26, 1 << 30, 1 << 34, 1 << 38):
                    if thr_w > 1e-7 and S > (1 << 18):
                        break
                    M = [0] * 9
                    ok_all = True
                    epairs = []
                    for j in range(nc):
                        cj = int(round(S * float(zc_n[j])))
                        if cj > 0:
                            epairs.append((j, cj))
                            hh = ext_his[j]
                            for t in range(9):
                                M[t] -= cj * hh[t]
                    Hb_int = []
                    Hb_keys = []
                    for bi in act_b:
                        gl = [self.loc_lines[li] for li in bin_ls[bi]]
                        gp_r = [self.used[pi] for pi in bin_ps[bi]]
                        hi = self._round_plane_bump(Hbs_n[bi], S, gp_r, gl)
                        if hi is None:
                            ok_all = False; break
                        if C.hi_min_eig(hi) >= -1e-12:
                            continue
                        Hb_int.append(hi); Hb_keys.append(key[bi])
                        for t in range(9):
                            M[t] -= hi[t]
                    if not ok_all:
                        continue
                    Hw_int = []
                    for qi in act_q:
                        hi = self._round_plane_bump(Hws_n[qi], S, w_grays[qi], ())
                        if hi is None:
                            ok_all = False; break
                        if C.hi_min_eig(hi) >= -1e-12:
                            continue
                        Hw_int.append((wa[qi], hi, w_norms[qi]))
                        for t in range(9):
                            M[t] -= hi[t]
                    if ok_all and C.is_pd_z9(M):
                        cp_map = {}
                        n_new_solver = 0
                        Hw_int.sort(key=lambda x: -x[2])
                        for rank_q, (wi_q, hi_q, _) in enumerate(Hw_int):
                            gw = 0
                            for x in hi_q:
                                gw = math.gcd(gw, abs(x))
                            if gw > 1:
                                hi_q = [x // gw for x in hi_q]
                                coeff = gw
                            else:
                                coeff = 1
                            prom = (rank_q < 3)
                            cidx, is_new = self.add_word_cut(list(MC.rep_word(wi_q)), hi_q, mc_wi=wi_q, add_to_solver=prom)
                            if is_new and prom:
                                n_new_solver += 1
                            cp_map[("w", cidx)] = cp_map.get(("w", cidx), 0) + coeff
                        gp = []
                        for j, cj in epairs:
                            ek, ei = ext_tags[j]
                            if ek == "g":
                                gp.append([ei, int(cj)])
                            else:
                                cp_map[(ek, ei)] = cp_map.get((ek, ei), 0) + int(cj)
                        gg = 0
                        for hi in Hb_int:
                            for x in hi:
                                gg = math.gcd(gg, abs(x))
                        for v in cp_map.values():
                            gg = math.gcd(gg, v)
                        for _, gc in gp:
                            gg = math.gcd(gg, gc)
                        if gg > 1:
                            Hb_int = [[x // gg for x in hi] for hi in Hb_int]
                            cp_map = {kk: vv // gg for kk, vv in cp_map.items()}
                            gp = [[gi, gc // gg] for gi, gc in gp]
                        out_masks = ([expand_mask_z9(G57, self.used, self.loc_lines, Hb_int[ii], Hb_keys[ii])
                                      for ii in range(len(Hb_int))] if expand_masks else list(Hb_keys))
                        raw_cp = sorted(cp_map.items())
                        pid = self.register_prune(out_masks, Hb_int, raw_cp)
                        pnd = (["P", pid, sorted(gp)] if gp else ["P", pid])
                        if not g_stack:
                            self.global_curved_prunes[key] = pnd
                            if len(out_masks) >= 1 and len(self.global_subset_prunes) < 420:
                                self.global_subset_prunes.append((out_masks, pnd))
                        return False, None, pnd, n_new_solver, out_masks
            return None, last_G, None, 0, None
        return None, last_G, None, 0, None

    def get_word_id(self, mc_wi):
        if mc_wi not in self._wi_to_pid:
            self._wi_to_pid[mc_wi] = len(self.word_list)
            self.word_list.append(mc_wi)
        return self._wi_to_pid[mc_wi]

    def register_prune(self, masks, Hs, raw_cp):
        key = (tuple(masks), tuple(tuple(h) for h in Hs), tuple(sorted(raw_cp)))
        if key in self._prune_dedup:
            return self._prune_dedup[key]
        pid = len(self.raw_prunes)
        self.raw_prunes.append((list(masks), [list(h) for h in Hs], list(sorted(raw_cp))))
        self._prune_dedup[key] = pid
        return pid

    def get_empty_prune(self, raw_cp):
        return self.register_prune([], [], raw_cp)

    def register_w_witness(self, G):
        if len(self.w_witnesses) >= 24:
            return
        hv = E.hvec9(G)
        for old_hv, _ in self.w_witnesses:
            if float(np.linalg.norm(hv - old_hv)) < 0.015:
                return
        self.w_witnesses.append((hv, E.FastCone(self.MC, G=G * 3.0, force_complex=True)))

    def mask_lists(self, mk):
        r = self._ml_cache.get(mk)
        if r is not None:
            return r
        ls, ps = [], []
        x = mk & ((1 << self.nl) - 1)
        while x:
            lb = x & -x
            ls.append(lb.bit_length() - 1)
            x ^= lb
        x = mk >> self.nl
        while x:
            lb = x & -x
            ps.append(lb.bit_length() - 1)
            x ^= lb
        r = (ls, ps)
        if len(self._ml_cache) < 50000:
            self._ml_cache[mk] = r
        return r

    def separate_G(self, G, max_add=3, max_cuts=260, max_scan=180, full=False):
        """Fast targeted exact Z[sqrt(-3)] single-word separator (~5-15ms vs ~450ms full scan!).
        Checks `hot_words` first, then a rotating slice of `small_order` (or all if full=True)."""
        if G is None or len(self.word_cuts) >= max_cuts:
            return 0
        MC = self.MC; G57 = self.G57
        nw = MC.nw
        gv = E.hvec9(G)
        cone = E.FastCone(MC, G=G, tol=1e-9, force_complex=True)
        if full or nw <= max_scan + len(self.hot_words):
            cand_wis = list(self.hot_words) + [w for w in self.small_order if w not in self._hot_set]
        else:
            top_k = min(nw, max_scan // 2)
            sl = self.small_order[:top_k]
            rest_n = max_scan - top_k
            p0 = self._scan_pos % nw
            if p0 + rest_n <= nw:
                sl2 = self.small_order[p0:p0 + rest_n]
            else:
                sl2 = self.small_order[p0:] + self.small_order[:(p0 + rest_n) - nw]
            self._scan_pos = (p0 + rest_n) % nw
            seen_loc = set(self.hot_words)
            cand_wis = list(self.hot_words)
            for wi in sl:
                if wi not in seen_loc:
                    seen_loc.add(wi); cand_wis.append(wi)
            for wi in sl2:
                if wi not in seen_loc:
                    seen_loc.add(wi); cand_wis.append(wi)

        got = 0
        d, sd = 9, 4
        for wi in cand_wis:
            rm = MC.rset_masks[wi]
            if cone.in_K(rm):
                continue
            grays = [MC._l2g[r] for r in range(MC.nr) if (rm >> r) & 1]
            nb = len(grays)
            nvar = sd * nb
            rows, cols, vals = [], [], []
            for bi, gri in enumerate(grays):
                Bm = G57.Pmat9[gri]
                c0 = sd * bi
                ni, nj = np.nonzero(Bm)
                for i, j in zip(ni, nj):
                    rows.append(int(i)); cols.append(c0 + int(j)); vals.append(float(Bm[i, j]))
            r = d
            cones = [clarabel.ZeroConeT(d)]
            for bi in range(nb):
                c0 = sd * bi
                for j in range(sd):
                    rows.append(r + j); cols.append(c0 + j); vals.append(-1.0)
                r += sd
                cones.append(clarabel.SecondOrderConeT(sd))
            b = np.zeros(r); b[:d] = gv
            sol = clarabel.DefaultSolver(
                sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
                sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
                b, cones, self.st
            ).solve()
            if str(sol.status).split(".")[-1] not in C.INFEAS:
                continue
            z = np.array(sol.z[:d])
            hv = z / C.DW9
            if float(np.dot(z, gv)) > 0:
                hv = -hv
            nrm_h = max(float(np.linalg.norm(hv)), 1e-30)
            hv_n = hv / nrm_h
            # Exact binary-search integer rounding up to S=2^28 so tight boundary violations aren't dropped!
            hi = None
            for S in (1 << 12, 1 << 16, 1 << 20, 1 << 24, 1 << 28):
                cand = [int(round(S * float(hv_n[t]) / float(Z9_DIV[t]))) for t in range(9)]
                def _pok(h):
                    return all(C.psd_plane_fast(G57.plane_info[gri], h) for gri in grays)
                if not _pok(cand):
                    lo, hb = 0, 8
                    ok_b = True
                    while not _pok([cand[0]+hb, cand[1]+hb, cand[2]+hb] + cand[3:]):
                        hb *= 2
                        if hb > S:
                            ok_b = False; break
                    if not ok_b:
                        continue
                    while lo + 1 < hb:
                        mid = (lo + hb) // 2
                        if _pok([cand[0]+mid, cand[1]+mid, cand[2]+mid] + cand[3:]):
                            hb = mid
                        else:
                            lo = mid
                    cand = [cand[0]+hb, cand[1]+hb, cand[2]+hb] + cand[3:]
                if float(np.dot(C.DW9 * C.hi_to_float9(cand), gv)) < -1e-9:
                    g = 0
                    for x in cand:
                        g = math.gcd(g, abs(x))
                    if g > 1:
                        cand = [x // g for x in cand]
                    hi = cand
                    break
            if hi is not None:
                _, is_new = self.add_word_cut(list(MC.rep_word(wi)), hi, mc_wi=wi, add_to_solver=True)
                if is_new:
                    got += 1
                    if got >= max_add or len(self.word_cuts) >= max_cuts:
                        break
        if got:
            self.sep_total += 1
        return got

    def active_cut_bundle(self, g_stack, G_ref=None, max_wcuts=135, use_all=False):
        """Return (tags, his, cut_f, cut_scale) using the compact `solver_wcut_ids` (<=135)
        + ALL sym_cuts + ALL g_stack so solve_tuple_in_box stays ~0.6ms/solve!"""
        if use_all:
            w_idxs = list(range(len(self.word_cuts)))
        else:
            w_idxs = list(self.solver_wcut_ids[:max_wcuts])

        tags = ([("w", i) for i in w_idxs]
                + [("s", i) for i in range(len(self.raw_scuts))]
                + [("g", i) for i in range(len(g_stack))])
        his = ([self.word_cuts[i][1] for i in w_idxs]
               + [s[2] for s in self.raw_scuts]
               + [list(g) for g in g_stack])
        if not his:
            return tags, his, np.zeros((0, 9), dtype=float), np.ones(0, dtype=float)
        cf_rows = []
        sc_rows = []
        for i in w_idxs:
            rw, sc = self._wcut_f[i]
            cf_rows.append(rw / sc); sc_rows.append(sc)
        for rw, sc in self._scut_f:
            cf_rows.append(rw / sc); sc_rows.append(sc)
        for g in g_stack:
            rw = C.DW9 * C.hi_to_float9(g)
            sc = max(float(np.linalg.norm(rw)), 1.0)
            cf_rows.append(rw / sc); sc_rows.append(sc)
        return tags, his, np.array(cf_rows, dtype=float), np.array(sc_rows, dtype=float)

    def check_box_empty_exact(self, g_stack):
        """If active word_cuts + raw_scuts + g_stack are infeasible, return exact
        ('P', pid) or ('P', pid, gp) leaf node (or raw empty_W dict at root if sym+g unused)."""
        tags, his, _, _ = self.active_cut_bundle(g_stack, use_all=True)
        if len(his) < 1:
            return None, None
        pairs = C.combine_cuts_to_pd(his, scales=(256, 4096, 65536, 1048576, 16777216, 268435456))
        if pairs is None:
            return None, None
        raw_cp = []
        gp = []
        for j, cj in pairs:
            kind, idx = tags[j]
            if kind == "g":
                gp.append([idx, int(cj)])
            else:
                raw_cp.append(((kind, idx), int(cj)))
        if not gp and all(k == "w" for (k, _), _ in raw_cp):
            ew_cuts = [[self.word_cuts[idx][0], [cc * x for x in self.word_cuts[idx][1]]]
                       for (_, idx), cc in raw_cp]
            return {"type": "empty_W", "cuts": ew_cuts}, None
        pid = self.get_empty_prune(raw_cp)
        node = (["P", pid, sorted(gp)] if gp else ["P", pid])
        return None, node

    def solve_tuple_in_box(self, masks, g_stack, cut_state, need_cert=False, box_cones=(), box_cache=None, expand_masks=True):
        """Check feasibility of `masks` tuple in current box.
        Returns (feasible, G_or_None, P_node_or_None)."""
        key = tuple(sorted(masks))
        if box_cache is not None and key in box_cache:
            f, G, pnd = box_cache[key]
            if f or (not need_cert) or pnd is not None:
                return f, G, pnd

        for m in key:
            if m == 0:
                if need_cert:
                    pid = self.register_prune([0], [[-1, -1, -1, 0, 0, 0, 0, 0, 0]], [])
                    pnd = ["P", pid]
                    if box_cache is not None:
                        box_cache[key] = (False, None, pnd)
                    return False, None, pnd
                if box_cache is not None:
                    box_cache[key] = (False, None, None)
                return False, None, None

        # Ultra-fast witness pre-filter (only when not needing cert!)
        if not need_cert and box_cones:
            for hv, cone in box_cones:
                if all(cone.feasible(m) for m in key):
                    G = E.hmat9(hv)
                    if box_cache is not None:
                        box_cache[key] = (True, G, None)
                    return True, G, None

        tags, his, cut_f, cut_scale = cut_state
        nc = len(his)
        self.nsolve_total += 1
        d, sd = 9, 4
        k = len(key)
        bin_ls, bin_ps = [], []
        tot_l = tot_p = 0
        for mk in key:
            ls, ps = self.mask_lists(mk)
            bin_ls.append(ls); bin_ps.append(ps)
            tot_l += len(ls); tot_p += len(ps)

        nvar = d + tot_l + sd * tot_p
        rows, cols, vals, b = [], [], [], []
        r = 0
        for i in range(3):
            rows.append(r); cols.append(i); vals.append(1.0)
        b.append(1.0); r += 1
        brow0 = r
        l_off = d
        p_off = d + tot_l
        for bi in range(k):
            for li in bin_ls[bi]:
                lv = self.Lvec[li]
                for i in range(d):
                    v = float(lv[i])
                    if v != 0.0:
                        rows.append(r + i); cols.append(l_off); vals.append(v)
                l_off += 1
            for pi in bin_ps[bi]:
                Pm = self.Pmat[pi]
                nzi, nzj = np.nonzero(Pm)
                for ii, jj in zip(nzi, nzj):
                    rows.append(r + int(ii)); cols.append(p_off + int(jj)); vals.append(float(Pm[ii, jj]))
                p_off += sd
            for i in range(d):
                rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
            r += d
        cones = [clarabel.ZeroConeT(r)]
        crow0 = r
        if nc > 0:
            for j in range(nc):
                for i in range(d):
                    v = float(cut_f[j, i])
                    if v != 0.0:
                        rows.append(r + j); cols.append(i); vals.append(-v)
                b.append(0.0)
            r += nc
            cones.append(clarabel.NonnegativeConeT(nc))
        if tot_l > 0:
            for li in range(tot_l):
                rows.append(r + li); cols.append(d + li); vals.append(-1.0); b.append(0.0)
            r += tot_l
            cones.append(clarabel.NonnegativeConeT(tot_l))
        p_off = d + tot_l
        for _ in range(tot_p):
            for jj in range(sd):
                rows.append(r + jj); cols.append(p_off + jj); vals.append(-1.0); b.append(0.0)
            p_off += sd; r += sd
            cones.append(clarabel.SecondOrderConeT(sd))

        sol = clarabel.DefaultSolver(
            sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
            sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
            np.array(b), cones, self.st
        ).solve()
        status = str(sol.status).split(".")[-1]
        if status in C.SOLVED:
            G = E.hmat9(np.array(sol.x[:d]))
            G = (G + G.conj().T) * 0.5
            if box_cache is not None:
                box_cache[key] = (True, G, None)
            return True, G, None
        if status not in C.INFEAS:
            return True, None, None
        if not need_cert:
            if box_cache is not None:
                box_cache[key] = (False, None, None)
            return False, None, None

        # Round Farkas dual cleanly to exact Z[sqrt(-3)] with unscaled cut coeffs!
        zb = np.array(sol.z[brow0:brow0 + d * k]).reshape(k, d)
        zc_raw = (np.maximum(0.0, np.array(sol.z[crow0:crow0 + nc])) / cut_scale) if nc > 0 else np.zeros(0)
        # Determine global sign for -sum H_r - sum c_j L_j > 0
        Hfs = [zb[bi] / C.DW9 for bi in range(k)]
        # Clarabel Farkas certificate for Ax+s=b has A^T z = 0, b^T z < 0.
        # Here row 0 is Tr(G)=1 (b_0=1 => z_0 < 0); columns 0..8 give z_0 * I - sum zb[bi] - sum zc_j * cut_f[j] = 0
        # Wait: verify sign by checking min eig of -(sum Hfs + sum zc * his)!
        cut_sum_f = np.zeros(9, dtype=float)
        if nc > 0:
            for j in range(nc):
                if zc_raw[j] > 0:
                    cut_sum_f += zc_raw[j] * C.hi_to_float9(his[j])
        ev_p = float(np.linalg.eigvalsh(E.hmat9(-(sum(Hfs) + cut_sum_f)))[0])
        ev_n = float(np.linalg.eigvalsh(E.hmat9(sum(Hfs) + cut_sum_f))[0])
        sgn = 1.0 if ev_p >= ev_n else -1.0
        if sgn < 0:
            Hfs = [-h for h in Hfs]
            zc_raw = np.maximum(0.0, -np.array(sol.z[crow0:crow0 + nc])) / cut_scale if nc > 0 else np.zeros(0)

        h_norm = max(
            max((float(np.linalg.norm(h)) for h in Hfs), default=0.0),
            float(np.max(zc_raw * np.array([max(1.0, float(np.linalg.norm(C.hi_to_float9(hh)))) for hh in his]))) if nc > 0 else 0.0,
            1e-30,
        )
        Hfs_n = [h / h_norm for h in Hfs]
        zc_n = zc_raw / h_norm

        pnd = None
        for S in (1 << 10, 1 << 14, 1 << 18, 1 << 22, 1 << 26, 1 << 30, 1 << 34, 1 << 38):
            c_pairs = []
            M = [0] * 9
            for j in range(nc):
                cj = int(round(S * float(zc_n[j])))
                if cj > 0:
                    c_pairs.append((j, cj))
                    hh = his[j]
                    for t in range(9):
                        M[t] -= cj * hh[t]
            Hs_int = []
            ok_all = True
            for bi in range(k):
                hv = Hfs_n[bi]
                hi = [int(round(S * float(hv[t]) / float(Z9_DIV[t]))) for t in range(9)]
                g_lines = [self.loc_lines[li] for li in bin_ls[bi]]
                g_planes = [self.used[pi] for pi in bin_ps[bi]]
                # Minimum exact integer diagonal bump making hi valid on all lines & planes of bin bi!
                # First lines (exact linear lower bound)
                bump = 0
                h0, h1, h2, h3, h4, h5, h6, h7, h8 = hi
                for gi in g_lines:
                    q = self.G57.lines_q9[gi]
                    val = (q[0]*h0 + q[1]*h1 + q[2]*h2 + q[3]*h3 + q[4]*h4
                           + q[5]*h5 + q[6]*h6 + q[7]*h7 + q[8]*h8)
                    if val < 0:
                        den = q[0] + q[1] + q[2]
                        b_need = (-val + den - 1) // den
                        if b_need > bump:
                            bump = b_need
                if bump:
                    hi[0] += bump; hi[1] += bump; hi[2] += bump
                # Next planes (exact binary search for minimal nonnegative extra bump)
                def planes_ok(h):
                    return all(C.psd_plane_fast(self.G57.plane_info[ri], h) for ri in g_planes)
                if not planes_ok(hi):
                    lo, hb = 0, max(8, bump + 8)
                    while not planes_ok([hi[0]+hb, hi[1]+hb, hi[2]+hb] + hi[3:]):
                        hb *= 2
                        if hb > S * 4:
                            ok_all = False; break
                    if not ok_all:
                        break
                    while lo + 1 < hb:
                        mid = (lo + hb) // 2
                        if planes_ok([hi[0]+mid, hi[1]+mid, hi[2]+mid] + hi[3:]):
                            hb = mid
                        else:
                            lo = mid
                    hi = [hi[0]+hb, hi[1]+hb, hi[2]+hb] + hi[3:]
                Hs_int.append(hi)
                for t in range(9):
                    M[t] -= hi[t]
            if ok_all and C.is_pd_z9(M):
                # Drop redundant zero/common gcd
                g = 0
                for hi in Hs_int:
                    for x in hi:
                        g = math.gcd(g, abs(x))
                for _, cj in c_pairs:
                    g = math.gcd(g, cj)
                if g > 1:
                    Hs_int = [[x // g for x in hi] for hi in Hs_int]
                    c_pairs = [(j, cj // g) for j, cj in c_pairs]
                out_masks = ([expand_mask_z9(self.G57, self.used, self.loc_lines, Hs_int[bi], key[bi])
                              for bi in range(k)] if expand_masks else list(key))
                raw_cp = []; gp = []
                for j, cj in c_pairs:
                    kind, idx = tags[j]
                    if kind == "g":
                        gp.append([idx, int(cj)])
                    else:
                        raw_cp.append(((kind, idx), int(cj)))
                pid = self.register_prune(out_masks, Hs_int, raw_cp)
                pnd = (["P", pid, sorted(gp)] if gp else ["P", pid])
                break

        if pnd is not None and box_cache is not None:
            box_cache[key] = (False, None, pnd)
        return False, None, pnd


def _uses_g_depth(node, d):
    stk = [node]
    while stk:
        nd = stk.pop()
        tg = nd[0]
        if tg == "P":
            if len(nd) == 3 and any(gi == d for gi, _ in nd[2]):
                return True
        elif tg == "G":
            stk.append(nd[2]); stk.append(nd[3])
        elif tg == "F":
            stk.append(nd[3])
        elif tg == "B":
            stk.extend(nd[2])
    return False


def _shift_g_depths_down(node, removed_d):
    """After collapsing a G-split at depth `removed_d`, decrement any gp index > removed_d."""
    tg = node[0]
    if tg == "P":
        if len(node) == 2:
            return node
        new_gp = [[(gi - 1 if gi > removed_d else gi), gc] for gi, gc in node[2]]
        return ["P", node[1], new_gp]
    if tg == "G":
        return ["G", node[1], _shift_g_depths_down(node[2], removed_d), _shift_g_depths_down(node[3], removed_d)]
    if tg == "F":
        return ["F", node[1], node[2], _shift_g_depths_down(node[3], removed_d)]
    if tg == "B":
        return ["B", node[1], [_shift_g_depths_down(ch, removed_d) for ch in node[2]]]
    raise ValueError(tg)


def _match_sub(pmasks, bins):
    k = len(pmasks); nb = len(bins)
    if k > nb:
        return False
    def rec(pi, used):
        if pi == k:
            return True
        pm = pmasks[pi]
        for r in range(nb):
            if not ((used >> r) & 1) and (bins[r] & ~pm) == 0:
                if rec(pi + 1, used | (1 << r)):
                    return True
        return False
    return rec(0, 0)


def _check_bins_pruned_box(ctx, bins, g_stack, cut_state, box_cones, box_cache, need_cert=False, max_sub=None, box_sub_prunes=()):
    """Check if `bins` tuple is infeasible in box (1us subset cache first, then 1-bin, 2-bin, full)."""
    hit = ctx.match_cached_subset(bins, box_sub_prunes)
    if hit is not None:
        return True, hit, None
    nb = len(bins)
    if max_sub is None:
        max_sub = nb
    for r in range(nb):
        f, _, pnd = ctx.solve_tuple_in_box((bins[r],), g_stack, cut_state, need_cert=need_cert,
                                           box_cones=box_cones, box_cache=box_cache)
        if not f:
            return True, pnd, None
    if nb >= 2 and max_sub >= 2:
        for i in range(nb):
            for j in range(i + 1, nb):
                f, _, pnd = ctx.solve_tuple_in_box((bins[i], bins[j]), g_stack, cut_state, need_cert=need_cert,
                                                   box_cones=box_cones, box_cache=box_cache)
                if not f:
                    return True, pnd, None
    if nb >= 3 and max_sub >= nb:
        f, G, pnd = ctx.solve_tuple_in_box(bins, g_stack, cut_state, need_cert=need_cert,
                                           box_cones=box_cones, box_cache=box_cache)
        if not f:
            return True, pnd, None
        return False, None, G
    if nb >= 1:
        f, G, pnd = ctx.solve_tuple_in_box(bins, g_stack, cut_state, need_cert=need_cert,
                                           box_cones=box_cones, box_cache=box_cache)
        if not f:
            return True, pnd, None
        return False, None, G
    return False, None, None


def _filter_box_cones(ctx, cut_state):
    _, _, cut_f, _ = cut_state
    if not ctx.w_witnesses:
        return []
    if len(cut_f) == 0:
        return list(ctx.w_witnesses)
    out = []
    for hv, cone in ctx.w_witnesses:
        if float(np.min(cut_f @ hv)) >= -1e-9:
            out.append((hv, cone))
    return out


def _build_clique_B_tree(ctx, cl_mc_wis, pair_pnodes, K):
    """Convert a verified (K+1)-clique on `cl_mc_wis` with dict (i,j)->P_node into a
    compact B/P subtree of (K+1) B-nodes and K(K+1)/2 P-leaves (21 nodes for K=5, 14 for K=4)."""
    wids = [ctx.get_word_id(w) for w in cl_mc_wis]
    def rec(i):
        # Words 0..i-1 sit in bins 0..i-1
        subs = [pair_pnodes[(r, i)] for r in range(i)]
        if i < K:
            subs.append(rec(i + 1))
        return ["B", wids[i], subs]
    return rec(0)


def _seed_words_at_G(ctx, G_c, extra_wis=(), seed=0, try_cg=False, prefer_refute=False):
    """Find a local (K+1)-clique AND/OR a compact K-partition refutation core S at fixed G_c in W!
    Returns (clique_wis, ref_S_wis, cg_lb_or_None)."""
    MC = ctx.MC; K = ctx.K
    cone = E.FastCone(MC, G=G_c * 3.0, force_complex=True)
    top_n = min(MC.nw, 1000)
    stride = max(1, top_n // 55)
    hp = list(dict.fromkeys(ctx.hard_order[:45] + ctx.hard_order[45:top_n:stride]))[:100]
    best_cl = []
    if not prefer_refute:
        if len(extra_wis) == K + 1:
            if all(not cone.feasible(ctx.eligs[extra_wis[i]] & ctx.eligs[extra_wis[j]])
                   for i in range(K + 1) for j in range(i + 1, K + 1)):
                best_cl = list(extra_wis)
        if len(best_cl) < K + 1:
            # Fast clique probe (~0.1s instead of 6.5s!)
            cl = E.find_clique(MC, cone, hp[:46], K + 1, budget=1800)
            if len(cl) > len(best_cl):
                best_cl = list(cl[:K + 1])
        if len(best_cl) == K + 1:
            return best_cl, list(best_cl), None
        if len(best_cl) >= K and len(hp) > 46:
            cl2 = E.find_clique(MC, cone, hp[:85], K + 1, budget=5000)
            if len(cl2) > len(best_cl):
                best_cl = list(cl2[:K + 1])
            if len(best_cl) == K + 1:
                return best_cl, list(best_cl), None

    # Fast local K-partition refutation core at G_c (typically 10..20 words in 0.05s!)
    seeds = list(best_cl) + [w for w in extra_wis[:10] if w not in best_cl]
    for w in hp:
        if len(seeds) >= K + 3:
            break
        if w not in seeds:
            seeds.append(w)
    ok, S_ref, _ = RK.refute_kpart(MC, cone, K=K, seed_wis=seeds, max_steps=38,
                                   node_cap=12000, time_cap=1.2)
    if ok and S_ref:
        return best_cl, list(S_ref), None

    # Try rigorous CG LP-dual support seeding on top 350 hard words if fast refute_kpart missed
    cg_lb = None
    if try_cg:
        sub_wis = ctx.hard_order[:min(MC.nw, 400)]
        sub_masks = [MC.rset_masks[i] for i in sub_wis]
        MCs = E.MinConfig(MC.distinct, MC._sridx, rset_masks=sub_masks, is_complete=False,
                          precomp_gens=(MC.lines, MC.line_inc))
        cones = E.FastCone(MCs, G=G_c * 3.0, force_complex=True)
        pm = MCs.proj_masks(include_type_iii=False)
        pm_f = [c for c in pm if cones.feasible(E.col_elig(MCs, c))]
        rc = C.run_cg_rigorous(MCs, cones, init_cols=pm_f, stop_lb=K + 0.02, seconds=4.0,
                               max_iter=60, node_budget=18000, multi_col=6)
        cg_lb = rc["best_lb"]
        # Retry refute_kpart with larger budget!
        ok2, S_ref2, _ = RK.refute_kpart(MC, cone, K=K, seed_wis=seeds, max_steps=60,
                                         node_cap=45000, time_cap=4.0)
        if ok2 and S_ref2:
            return best_cl, list(S_ref2), cg_lb
    return best_cl, list(S_ref) if S_ref else seeds, cg_lb


def _solve_box_dfs(ctx, S_list, g_stack, cut_state, box_cones, box_cache, node_cap, deadline,
                   box_sub_prunes=(), curved_cache=None, use_inline_curved=True):
    """Run two-phase MRV DFS in a single G-box over word set `S_list`.
    When `use_inline_curved=True`:
      - Any leaf `not rem` surviving linear `cut_state` is immediately checked over curved W.
      - Any shallow 1-bin or 2-bin node whose linear witness `G` violates `w_act` is also
        checked over curved W (up to `curv_inner_cap=90` checks), slashing tree sizes 10x!"""
    K = ctx.K; eligs = ctx.eligs; MC = ctx.MC
    nodes = [0]; curv_hits = [0]; curv_inner = [0]
    if curved_cache is None:
        curved_cache = {}
    feas_curv = {}  # key -> w_act_len when last seen feasible
    def rec(rem, bins):
        if nodes[0] >= node_cap or time.time() > deadline:
            return ("AB", None, None)
        if bins:
            pr, _, G = _check_bins_pruned_box(ctx, bins, g_stack, cut_state, box_cones, box_cache,
                                              need_cert=False, box_sub_prunes=box_sub_prunes)
            if pr:
                nodes[0] += 1
                return ("P", bins, None)
            if use_inline_curved:
                nb_c = len(bins)
                if nb_c <= 2 and rem and curv_inner[0] < 140 and G is not None:
                    ck = tuple(sorted(bins))
                    if ck in curved_cache and curved_cache[ck] is False:
                        nodes[0] += 1
                        return ("P_CURV", bins, None)
                    if feas_curv.get(ck, -1) != len(ctx.w_act):
                        # Ultra-fast (~8ms!) curved-W check against converged w_act (ZERO 2ms/word in_K scan!)
                        curv_inner[0] += 1
                        jf, jG, _, _, _ = ctx.joint_certify_bins_curved_W(
                            bins, g_stack, max_rounds=1, max_w_act=175,
                            need_cert=False, fast_scan=0, deadline=deadline,
                        )
                        if jf is False:
                            curved_cache[ck] = False
                            curv_hits[0] += 1
                            nodes[0] += 1
                            return ("P_CURV", bins, None)
                        if jf is True:
                            feas_curv[ck] = len(ctx.w_act)
                elif not rem:
                    ck = tuple(sorted(bins))
                    if ck in curved_cache and curved_cache[ck] is False:
                        nodes[0] += 1
                        return ("P_CURV", bins, None)
                    jf, jG, _, _, _ = ctx.joint_certify_bins_curved_W(
                        bins, g_stack, max_rounds=3, max_w_act=175,
                        need_cert=False, fast_scan=20, deadline=deadline,
                    )
                    if jf is False:
                        curved_cache[ck] = False
                        curv_hits[0] += 1
                        nodes[0] += 1
                        return ("P_CURV", bins, None)
                    return ("SAT", bins, jG if jG is not None else G)
            elif not rem:
                return ("SAT", bins, G)
        elif not rem:
            return ("SAT", (), None)

        # Forced-move reduction (bin[r] subseteq elig[wi])
        for wi in rem:
            ew = eligs[wi]
            for r, b in enumerate(bins):
                if (b & ~ew) == 0:
                    nodes[0] += 1
                    nrem = [x for x in rem if x != wi]
                    res = rec(nrem, bins)
                    if res[0] in ("SAT", "AB"):
                        return res
                    return ("F", wi, (r, res))

        # MRV branching over up to 28 candidate words (conflict-killing words sit at FRONT of rem!)
        nb = len(bins)
        best_wi = None; best_sc = (999, 999999)
        cand_rem = rem if len(rem) <= 28 else rem[:28]
        for wi in cand_rem:
            ew = eligs[wi]
            ok_c = 0; tot_bits = 0
            for b in bins:
                it = b & ew
                if it:
                    f, _, _ = ctx.solve_tuple_in_box((it,), g_stack, cut_state, need_cert=False,
                                                     box_cones=box_cones, box_cache=box_cache)
                    if f:
                        ok_c += 1; tot_bits += it.bit_count()
            sc = (ok_c, tot_bits)
            if sc < best_sc:
                best_sc = sc; best_wi = wi
                if ok_c == 0:
                    break
        nrem = [x for x in rem if x != best_wi]
        ew = eligs[best_wi]
        nodes[0] += 1
        kids = []
        for r in range(nb):
            sub = rec(nrem, bins[:r] + (bins[r] & ew,) + bins[r+1:])
            if sub[0] in ("SAT", "AB"):
                return sub
            kids.append(sub)
        if nb < K:
            sub = rec(nrem, bins + (ew,))
            if sub[0] in ("SAT", "AB"):
                return sub
            kids.append(sub)
        return ("B", best_wi, kids)

    tag, a1, a2 = rec(list(S_list), ())
    return tag, a1, a2, nodes[0]


def _round_skeleton(ctx, skel, g_stack, cut_state, box_cache, box_sub_prunes=(), deadline=None):
    """Phase B: convert winning search skeleton into exact Z[sqrt(-3)] node tree."""
    tg = skel[0]
    if tg == "P":
        bins = skel[1]
        pr, pnd, _ = _check_bins_pruned_box(ctx, bins, g_stack, cut_state, (), box_cache,
                                            need_cert=True, box_sub_prunes=box_sub_prunes)
        if pr and pnd is not None:
            return pnd
        # Fallback: round via exact joint curved-W if linear rounding was tight!
        jf, _, jpnd, _, om = ctx.joint_certify_bins_curved_W(
            bins, g_stack, max_rounds=3, max_w_act=185, need_cert=True, expand_masks=True, deadline=deadline
        )
        if jf is False and jpnd is not None:
            if g_stack and om is not None and len(om) >= 1 and isinstance(box_sub_prunes, list) and len(box_sub_prunes) < 120:
                box_sub_prunes.append((om, jpnd))
            return jpnd
        return None
    if tg == "P_CURV":
        bins = skel[1]
        hit = ctx.match_cached_subset(bins, box_sub_prunes)
        if hit is not None:
            return hit
        # First try cheap linear rounding with existing cuts (up to 320) before minting fresh H_w cuts!
        cs_now = ctx.active_cut_bundle(g_stack, max_wcuts=135, use_all=(len(ctx.word_cuts) <= 320))
        pr, pnd, _ = _check_bins_pruned_box(ctx, bins, g_stack, cs_now, (), box_cache,
                                            need_cert=True, box_sub_prunes=box_sub_prunes)
        if pr and pnd is not None:
            return pnd
        jf, _, jpnd, _, om = ctx.joint_certify_bins_curved_W(
            bins, g_stack, max_rounds=2, max_w_act=185, need_cert=True, expand_masks=True, deadline=deadline
        )
        if jf is False and jpnd is not None:
            if g_stack and om is not None and len(om) >= 1 and isinstance(box_sub_prunes, list) and len(box_sub_prunes) < 280:
                box_sub_prunes.append((om, jpnd))
            return jpnd
        return None
    if tg == "F":
        wi, (r, sub) = skel[1], skel[2]
        rs = _round_skeleton(ctx, sub, g_stack, cut_state, box_cache, box_sub_prunes, deadline=deadline)
        if rs is None:
            return None
        return ["F", ctx.get_word_id(wi), r, rs]
    if tg == "B":
        wi, kids = skel[1], skel[2]
        rk = []
        for ch in kids:
            rc = _round_skeleton(ctx, ch, g_stack, cut_state, box_cache, box_sub_prunes, deadline=deadline)
            if rc is None:
                return None
            rk.append(rc)
        return ["B", ctx.get_word_id(wi), rk]
    raise ValueError(tg)


def _solve_box_recursive(ctx, g_stack, extra_wis, depth, max_g_depth, max_g_leaves,
                         local_node_cap, deadline, stats, seed=0, ref_G_hint=None,
                         parent_cl=(), parent_S=(), prefer_refute=False):
    """Try to refute all G in W(MC) cap Voronoi cap g_stack.
    Returns (root_special_dict_or_None, tree_node_or_None)."""
    if time.time() > deadline or stats["leaves"] >= max_g_leaves:
        return None, None
    K = ctx.K; MC = ctx.MC; eligs = ctx.eligs

    # Step 1: Fast Chebyshev center G_c (~1ms) + at most 1-3 fast targeted separations (~10ms each!)
    G_c = None
    max_sep_it = 3 if depth == 0 else 2
    for sep_it in range(max_sep_it):
        if time.time() > deadline:
            return None, None
        _, his, _, _ = ctx.active_cut_bundle(g_stack, G_ref=ref_G_hint, max_wcuts=90)
        st_b, tval, G_try = chebyshev_center_box(his)
        if st_b == "infeas" or (st_b == "ok" and tval < -1e-7):
            ew, pnd = ctx.check_box_empty_exact(g_stack)
            if ew is not None or pnd is not None:
                stats["empty_leaves"] += 1
                stats["leaves"] += 1
                return ew, pnd
            if G_try is None:
                return None, None
        if G_try is None:
            break
        min_ev = float(np.linalg.eigvalsh(G_try)[0])
        if min_ev < -1e-7:
            ew, pnd = ctx.check_box_empty_exact(g_stack)
            if ew is not None or pnd is not None:
                stats["empty_leaves"] += 1
                stats["leaves"] += 1
                return ew, pnd
            return None, None
        if min_ev < 0:
            G_try = G_try + (-min_ev + 1e-9) * np.eye(3)
            G_try /= np.trace(G_try).real
        got = ctx.separate_G(G_try, max_add=4, max_cuts=260, max_scan=(260 if depth == 0 else 120))
        G_c = G_try
        if got == 0:
            break

    # If ref_G_hint satisfies all active cuts (e.g. right child keeping parent's G_c!), reuse its S!
    reuse_parent = False
    if ref_G_hint is not None and (parent_S or parent_cl):
        _, _, cf_chk, _ = ctx.active_cut_bundle(g_stack, G_ref=ref_G_hint, max_wcuts=9999)
        if len(cf_chk) == 0 or float(np.min(cf_chk @ E.hvec9(ref_G_hint))) >= -1e-7:
            G_c = ref_G_hint
            reuse_parent = True
    if G_c is None:
        G_c = ref_G_hint if ref_G_hint is not None else (np.eye(3) / 3.0)

    # Step 2: Seed local clique / K-partition core S at G_c (0.000s when reusing parent!)
    if reuse_parent:
        cl, S_seed, cg_lb = list(parent_cl), list(parent_S), None
    else:
        # If ref_G_hint is I/3 (and satisfies cuts), prioritize seeding S at I/3 because
        # I/3 is maximal-capacity in W (always on every Voronoi cone boundary)!
        cl, S_seed, cg_lb = _seed_words_at_G(ctx, G_c, extra_wis=extra_wis, seed=seed + depth * 97,
                                             try_cg=False, prefer_refute=prefer_refute)
        if depth == 0 and len(cl) < K + 1 and float(np.linalg.norm(G_c - np.eye(3) / 3.0, "fro")) > 1e-3:
            _, _, cf_i3, _ = ctx.active_cut_bundle(g_stack, max_wcuts=9999)
            i3 = np.eye(3) / 3.0
            if len(cf_i3) == 0 or float(np.min(cf_i3 @ E.hvec9(i3))) >= -1e-7:
                c_i3 = E.FastCone(MC, G=np.eye(3), force_complex=True)
                if all(c_i3.in_K(MC.rset_masks[wi]) for wi in ctx.w_act[:40]):
                    ok_i, Si, _ = RK.refute_kpart(MC, c_i3, K=K, seed_wis=list(S_seed[:K + 4]),
                                                  max_steps=32, node_cap=8000, time_cap=0.8)
                    if ok_i and Si:
                        S_seed = list(dict.fromkeys(list(Si) + list(S_seed)))[:28]
                        G_c = i3
        if len(S_seed) <= K + 3 and len(cl) < K + 1:
            # Verify whether G_c is actually outside W(MC) on a full scan before escalating!
            got_f = ctx.separate_G(G_c, max_add=6, max_cuts=300, full=True)
            if got_f == 0:
                cl, S_seed, cg_lb = _seed_words_at_G(ctx, G_c, extra_wis=extra_wis, seed=seed + depth * 97, try_cg=True)
                if cg_lb is not None and cg_lb <= K + 1e-4 and E.check_in_W(MC, G_c, tol=1e-9)[0]:
                    ctx.alarm_G = {"eig": [round(float(x), 6) for x in np.linalg.eigvalsh(G_c)[::-1]],
                                   "hvec9": [round(float(x), 10) for x in E.hvec9(G_c)],
                                   "cg_lb": round(float(cg_lb), 6)}

    split_witness = None  # G_sat in box far from G_c
    # Step 3: Try zero-branching local (K+1)-clique first (with fast CEGAR pair separation)!
    # Also check box_cache inside clique step before overwriting!
    if len(cl) == K + 1:
        box_cache = {}
        for cr in range(4):
            if time.time() > deadline:
                return None, None
            cut_state = ctx.active_cut_bundle(g_stack, G_ref=None, max_wcuts=240)
            box_cones = _filter_box_cones(ctx, cut_state)
            _, _, cf_all, _ = cut_state
            if len(cf_all) > 0:
                for kk in [k for k, (f, g0, _) in box_cache.items()
                           if f and g0 is not None and float(np.min(cf_all @ E.hvec9(g0))) < -1e-9]:
                    del box_cache[kk]
            bad = []
            for i in range(K + 1):
                for j in range(i + 1, K + 1):
                    f, Gp, _ = ctx.solve_tuple_in_box((eligs[cl[i]] & eligs[cl[j]],), g_stack, cut_state,
                                                      need_cert=False, box_cones=box_cones, box_cache=box_cache)
                    if f:
                        bad.append((i, j, Gp))
            if not bad:
                # Round all K(K+1)/2 pairs!
                if depth == 0:
                    pair_pnds = {}
                    ok_r = True
                    for i in range(K + 1):
                        for j in range(i + 1, K + 1):
                            f, _, pnd = ctx.solve_tuple_in_box((eligs[cl[i]] & eligs[cl[j]],), g_stack, cut_state,
                                                               need_cert=True, box_cache=box_cache, expand_masks=False)
                            if f or pnd is None:
                                ok_r = False; break
                            pair_pnds[(i, j)] = pnd
                        if not ok_r:
                            break
                    if ok_r:
                        stats["clique_leaves"] += 1
                        stats["leaves"] += 1
                        return ("ROOT_CLIQUE", cl, pair_pnds), None
                else:
                    pair_pnds = {}
                    ok_r = True
                    for i in range(K + 1):
                        for j in range(i + 1, K + 1):
                            f, _, pnd = ctx.solve_tuple_in_box((eligs[cl[i]] & eligs[cl[j]],), g_stack, cut_state,
                                                               need_cert=True, box_cache=box_cache, expand_masks=True)
                            if f or pnd is None:
                                ok_r = False; break
                            pair_pnds[(i, j)] = pnd
                        if not ok_r:
                            break
                    if ok_r:
                        stats["clique_leaves"] += 1
                        stats["leaves"] += 1
                        return None, _build_clique_B_tree(ctx, cl, pair_pnds, K)
                break
            added = 0; best_d = 0.0
            for bi_p, bj_p, Gp in bad[:6]:
                if time.time() > deadline:
                    return None, None
                pmk = eligs[cl[bi_p]] & eligs[cl[bj_p]]
                jf, jG, jpnd, nnew, om = ctx.joint_certify_bins_curved_W(
                    (pmk,), g_stack, max_rounds=6, max_w_act=120, expand_masks=(depth > 0), deadline=deadline
                )
                if jf is False and jpnd is not None:
                    box_cache[(pmk,)] = (False, None, jpnd)
                    added += max(1, nnew)
                elif jf is True and jG is not None:
                    dist = float(np.linalg.norm(jG - G_c, "fro"))
                    if dist > best_d:
                        best_d = dist; split_witness = jG
                elif Gp is not None:
                    added += ctx.separate_G(Gp, max_add=2, max_cuts=320, max_scan=220)
            if added == 0:
                break

    # Step 4: Strong local B/F/P tree seeded by S_seed + IN-PLACE CURVED-W LEAF PRUNING!
    S = list(dict.fromkeys(S_seed))
    Sset = set(S)
    if len(S) > 32:
        S = S[:32]; Sset = set(S)
    max_s_add = 24 if depth == 0 else 10
    s_added = 0
    cand_pool_all = (ctx.hard_order if MC.nw <= 2600
                     else list(dict.fromkeys(ctx.hard_order[:1200] + ctx.hard_order[1200::max(1, (MC.nw - 1200) // 1000)])))
    cut_state = ctx.active_cut_bundle(g_stack, max_wcuts=135)
    box_cones = _filter_box_cones(ctx, cut_state)
    box_cache = {}
    box_sub_prunes = []
    curved_cache = {}
    box_ncap = local_node_cap if depth == 0 else max(400, int(local_node_cap * (0.75 ** min(depth, 3))))
    if depth >= max_g_depth:
        box_ncap = local_node_cap

    rem_t = max(0.5, deadline - time.time())
    if depth >= max_g_depth:
        local_dead = deadline
    elif depth == 0:
        local_dead = min(deadline, time.time() + min(24.0, rem_t * 0.65))
    else:
        local_dead = min(deadline, time.time() + min(8.0, rem_t * 0.48))
    last_G_sat = None
    for step in range(44):
        if time.time() > local_dead:
            break
        tg, a1, a2, nd = _solve_box_dfs(ctx, S, g_stack, cut_state, box_cones, box_cache,
                                        box_ncap, local_dead, box_sub_prunes=box_sub_prunes,
                                        curved_cache=curved_cache, use_inline_curved=True)
        stats["dfs_nodes"] += nd
        if tg in ("P", "P_CURV", "F", "B"):
            # Give Phase B rounding generous slack (+10s grace beyond local_dead up to deadline+8s) so winning trees never abort mid-round!
            node = _round_skeleton(ctx, (tg, a1, a2), g_stack, cut_state, box_cache,
                                   box_sub_prunes=box_sub_prunes, deadline=deadline + 8.0)
            if node is not None:
                stats["tree_leaves"] += 1
                stats["leaves"] += 1
                return None, node
            break
        if tg == "AB":
            break
        lbins, gw = a1, a2
        # Fast SAT leaf double-check against 80 rotating words (0.15s, NOT full 6561=12s!)
        if gw is not None and len(ctx.w_act) < 180:
            gv_w = E.hvec9(gw)
            near_wit = any(float(np.linalg.norm(gv_w - oh)) < 1e-4 for oh, _ in ctx.w_witnesses)
            if not near_wit:
                cone_f = E.FastCone(MC, G=gw, tol=1e-9, force_complex=True)
                scan_n = min(MC.nw, 90 if (step % 3 != 2) else 280)
                p0 = ctx._scan_pos % MC.nw
                sl = (ctx.small_order[p0:p0 + scan_n] if p0 + scan_n <= MC.nw
                      else ctx.small_order[p0:] + ctx.small_order[:(p0 + scan_n) - MC.nw])
                ctx._scan_pos = (p0 + scan_n) % MC.nw
                wa_add = 0
                for wi in sl:
                    if wi not in ctx._w_act_set and not cone_f.in_K(MC.rset_masks[wi]):
                        ctx.add_w_act(wi); wa_add += 1
                        if wa_add >= 5 or len(ctx.w_act) >= 180:
                            break
                if wa_add > 0:
                    continue
        if gw is not None:
            last_G_sat = gw
            dist = float(np.linalg.norm(gw - G_c, "fro"))
            if dist > 0.015 and (split_witness is None or dist > float(np.linalg.norm(split_witness - G_c, "fro"))):
                split_witness = gw
            if depth < max_g_depth and dist > 0.035 and (nd > box_ncap * 0.45 or s_added >= max_s_add):
                break
        if s_added >= max_s_add or len(S) >= 54:
            break
        lG = gw
        cands = sorted(
            (wi for wi in cand_pool_all if wi not in Sset),
            key=lambda wi: (max((b & eligs[wi]).bit_count() for b in lbins),
                            sum((b & eligs[wi]).bit_count() for b in lbins)),
        )[:32]
        cg = E.FastCone(MC, G=(lG * 3.0 if lG is not None else G_c * 3.0), force_complex=True)
        bwi = None; bsc = (999, 999999)
        for wi in cands:
            ew = eligs[wi]; okb = 0; tp = 0
            for b in lbins:
                it = b & ew
                if it and cg.feasible(it):
                    okb += 1; tp += it.bit_count()
            if (okb, tp) < bsc:
                bsc = (okb, tp); bwi = wi
                if okb == 0:
                    break
        if bwi is None:
            break
        # Put newly added conflict-killing word at FRONT of S so MRV sees it immediately!
        S.insert(0, bwi); Sset.add(bwi); s_added += 1

    # Step 5: Exact tautological G-space halfspace split `["G", L_z9, left, right]`!
    if depth >= max_g_depth or time.time() > deadline or stats["leaves"] >= max_g_leaves:
        return None, None

    L_z9 = None
    G_pos_hint = None; G_neg_hint = G_c
    cand_w = split_witness if split_witness is not None else last_G_sat
    if cand_w is not None and float(np.linalg.norm(cand_w - G_c, "fro")) > 0.005:
        L_z9 = make_bisect_L_z9(G_c, cand_w)
        G_pos_hint = cand_w
    if L_z9 is None:
        _, his, _, _ = ctx.active_cut_bundle(g_stack, G_ref=G_c, max_wcuts=80)
        spn, g_lo, g_hi = widest_pair_in_box(his)
        if g_lo is not None and g_hi is not None and spn > 1e-6:
            L_z9 = make_bisect_L_z9(g_lo, g_hi)
            G_neg_hint = None; G_pos_hint = None
    if L_z9 is None:
        return None, None

    neg_L = [-x for x in L_z9]
    stats["g_splits"] += 1
    stats["max_g_depth"] = max(stats["max_g_depth"], depth + 1)

    # Solve RIGHT (-L, keeps G_c -> reuses parent cl/S!) first!
    _, r_node = _solve_box_recursive(
        ctx, g_stack + (neg_L,), extra_wis, depth + 1, max_g_depth, max_g_leaves,
        local_node_cap, deadline, stats, seed=seed + 31, ref_G_hint=G_neg_hint,
        parent_cl=(cl if G_neg_hint is not None else ()),
        parent_S=(S_seed if G_neg_hint is not None else ()),
    )
    if r_node is None:
        return None, None
    if not _uses_g_depth(r_node, depth):
        stats["collapsed"] += 1
        return None, _shift_g_depths_down(r_node, depth)

    _, l_node = _solve_box_recursive(
        ctx, g_stack + (L_z9,), (), depth + 1, max_g_depth, max_g_leaves,
        local_node_cap, deadline, stats, seed=seed + 67, ref_G_hint=G_pos_hint,
    )
    if l_node is None:
        return None, None
    if not _uses_g_depth(l_node, depth):
        stats["collapsed"] += 1
        return None, _shift_g_depths_down(l_node, depth)

    return None, ["G", L_z9, l_node, r_node]


def _compact_tree_output(ctx, tree_node):
    """Compact words, word_cuts, sym_cuts, and prunes to strictly referenced items only!"""
    used_wids = set()
    used_pids = set()
    stk = [tree_node]
    n_nodes = 0; n_G = 0
    while stk:
        nd = stk.pop(); n_nodes += 1
        tg = nd[0]
        if tg == "P":
            used_pids.add(nd[1])
        elif tg == "G":
            n_G += 1; stk.append(nd[2]); stk.append(nd[3])
        elif tg == "F":
            used_wids.add(nd[1]); stk.append(nd[3])
        elif tg == "B":
            used_wids.add(nd[1]); stk.extend(nd[2])

    # Handle rare case where all leaves were empty-mask P nodes (need >=1 word per schema)
    if not used_wids:
        used_wids.add(ctx.get_word_id(0))

    w_ord = sorted(used_wids)
    w_map = {old: new for new, old in enumerate(w_ord)}
    out_words = [list(ctx.MC.rep_word(ctx.word_list[old])) for old in w_ord]

    used_wc = set(); used_sc = set()
    for pid in used_pids:
        for (kind, idx), _ in ctx.raw_prunes[pid][2]:
            if kind == "w": used_wc.add(idx)
            else: used_sc.add(idx)
    wc_ord = sorted(used_wc)
    sc_ord = sorted(used_sc)
    wc_map = {old: new for new, old in enumerate(wc_ord)}
    out_cuts = [ctx.word_cuts[i] for i in wc_ord]
    sc_map = {old: len(out_cuts) + new for new, old in enumerate(sc_ord)}
    out_scuts = [ctx.raw_scuts[i] for i in sc_ord]

    p_ord = sorted(used_pids)
    p_map = {old: new for new, old in enumerate(p_ord)}
    out_prunes = []
    for old in p_ord:
        masks, Hs, raw_cp = ctx.raw_prunes[old]
        cp = [[(wc_map[idx] if kind == "w" else sc_map[idx]), cc] for (kind, idx), cc in raw_cp]
        cp.sort(key=lambda x: x[0])
        out_prunes.append([masks, Hs, cp])

    def remap(nd):
        tg = nd[0]
        if tg == "P":
            return ["P", p_map[nd[1]]] if len(nd) == 2 else ["P", p_map[nd[1]], nd[2]]
        if tg == "G":
            return ["G", nd[1], remap(nd[2]), remap(nd[3])]
        if tg == "F":
            return ["F", w_map[nd[1]], nd[2], remap(nd[3])]
        if tg == "B":
            return ["B", w_map[nd[1]], [remap(ch) for ch in nd[2]]]
        raise ValueError(tg)

    cobj = {
        "type": "tree", "K": ctx.K,
        "words": out_words, "cuts": out_cuts,
        "prunes": out_prunes, "tree": remap(tree_node),
    }
    if out_scuts:
        cobj["voronoi_F"] = list(T23.DEFAULT_VORONOI_F)
        cobj["sym_cuts"] = out_scuts
    return cobj, n_nodes, n_G, len(out_cuts), len(out_scuts), len(out_prunes)


def _compact_root_clique(ctx, cl, pair_pnds):
    used_wc = set(); used_sc = set()
    for pnd in pair_pnds.values():
        pid = pnd[1]
        for (kind, idx), _ in ctx.raw_prunes[pid][2]:
            if kind == "w": used_wc.add(idx)
            else: used_sc.add(idx)
    wc_ord = sorted(used_wc); sc_ord = sorted(used_sc)
    wc_map = {old: new for new, old in enumerate(wc_ord)}
    out_cuts = [ctx.word_cuts[i] for i in wc_ord]
    sc_map = {old: len(out_cuts) + new for new, old in enumerate(sc_ord)}
    out_scuts = [ctx.raw_scuts[i] for i in sc_ord]
    out_pairs = []
    K = ctx.K
    for i in range(K + 1):
        for j in range(i + 1, K + 1):
            pid = pair_pnds[(i, j)][1]
            _, Hs, raw_cp = ctx.raw_prunes[pid]
            cp = [[(wc_map[idx] if kind == "w" else sc_map[idx]), cc] for (kind, idx), cc in raw_cp]
            cp.sort(key=lambda x: x[0])
            out_pairs.append([i, j, Hs[0], cp])
    cobj = {
        "type": "clique", "K": K,
        "words": [list(ctx.MC.rep_word(w)) for w in cl],
        "cuts": out_cuts, "pairs": out_pairs,
    }
    if out_scuts:
        cobj["voronoi_F"] = list(T23.DEFAULT_VORONOI_F)
        cobj["sym_cuts"] = out_scuts
    return cobj, len(out_cuts), len(out_scuts)


def certify_orbit_r6(G57, sgr, K, max_exact=8000, n_pool=1400, extra_words=(),
                     w_budget=4.5, total_budget=22.0, local_node_cap=650,
                     max_g_depth=8, max_g_leaves=64, use_voronoi=True,
                     prefer_refute=False, seed=0, ref_G_hint=None):
    """Full Round 6 exact all-state Z[sqrt(-3)] certifier with adaptive separation,
    refute_kpart/LP-dual seeding, maximal mask expansion, Voronoi cuts, and G-splitting."""
    t0 = time.time()
    MC, used, loc_lines, extra_wis = W.build_setting_mc(
        G57, sgr, n_pool=n_pool, max_exact=max_exact, seed=seed, extra_words=extra_words,
    )
    cw, init_cuts, active_wis, ref_G, max_span = build_tight_W_cuts_r6(
        G57, sgr, MC, w_budget=w_budget, max_cuts=110, max_active=140, n_rand_harvest=18, seed=seed + 2026,
    )
    if cw is not None:
        return cw, {"tier": "empty_W", "n_cuts": len(cw["cuts"]), "sec": round(time.time() - t0, 3)}

    stab_sz = 1; raw_scuts = []
    if use_voronoi:
        stab_sz, raw_scuts = T23.compute_stabilizer_voronoi(G57, sgr, T23.DEFAULT_VORONOI_F, max_sym=24)

    # Shift ref_G into Voronoi fundamental domain if using Voronoi cuts
    gh = ref_G_hint if ref_G_hint is not None else (ref_G if ref_G is not None else np.eye(3) / 3.0)
    if stab_sz > 1 and raw_scuts:
        Fm = E.hmat9(C.hi_to_float9(T23.DEFAULT_VORONOI_F))
        z_c = [np.exp(1j * np.pi * k / 3.0) for k in range(6)]
        sset = {frozenset(s) for s in sgr}
        best_G = gh; best_v = -1e18
        for spec, rp in zip(G57.g432_specs, G57.g432_rperms):
            if all(frozenset(rp[r] for r in s) in sset for s in sgr):
                perm, ai, bi, cjf = spec
                diag = [1.0 + 0j, z_c[ai], z_c[bi]]
                U = np.zeros((3, 3), dtype=complex)
                for r in range(3):
                    U[r, perm[r]] = diag[perm[r]]
                Gg = U @ (gh.conj() if cjf else gh) @ U.conj().T
                v = float(np.trace(Fm @ Gg).real)
                if v > best_v:
                    best_v = v; best_G = Gg
        gh = best_G

    ctx = SharedOrbitContext(G57, sgr, MC, used, loc_lines, init_cuts, raw_scuts, K)
    if active_wis:
        ctx.add_hot_words(active_wis[:80], max_seed_act=48)
    # Register Voronoi-shifted verified witness `gh` if provided or full-scan verified `ref_G`
    if ref_G_hint is not None or ref_G is not None:
        _c_h = E.FastCone(MC, G=gh, tol=1e-9, force_complex=True)
        if all(_c_h.in_K(MC.rset_masks[wi]) for wi in ctx.w_act[:48]):
            ctx.register_w_witness(gh)
    deadline = t0 + total_budget
    stats = {"leaves": 0, "empty_leaves": 0, "clique_leaves": 0, "tree_leaves": 0,
             "g_splits": 0, "max_g_depth": 0, "collapsed": 0, "dfs_nodes": 0}

    spec, tnode = _solve_box_recursive(
        ctx, (), extra_wis, 0, max_g_depth, max_g_leaves,
        local_node_cap, deadline, stats, seed=seed, ref_G_hint=gh,
        prefer_refute=prefer_refute,
    )
    sec = round(time.time() - t0, 3)
    if isinstance(spec, dict) and spec.get("type") == "empty_W":
        return spec, {"tier": "empty_W", "n_cuts": len(spec["cuts"]), "sec": sec}
    if isinstance(spec, tuple) and spec[0] == "ROOT_CLIQUE":
        cobj, nc, ns = _compact_root_clique(ctx, spec[1], spec[2])
        return cobj, {"tier": "clique", "n_cuts": nc, "n_sym": ns, "stab": stab_sz,
                      "nsolve": ctx.nsolve_total, "sec": sec}
    if tnode is not None:
        cobj, n_nodes, n_G, nc, ns, npr = _compact_tree_output(ctx, tnode)
        return cobj, {"tier": "tree", "nodes": n_nodes, "nG": n_G,
                      "n_words": len(cobj["words"]), "n_cuts": nc, "n_sym": ns,
                      "n_prunes": npr, "leaves": stats["leaves"],
                      "clq_leaves": stats["clique_leaves"], "emp_leaves": stats["empty_leaves"],
                      "max_gd": stats["max_g_depth"], "collapsed": stats["collapsed"],
                      "stab": stab_sz, "nsolve": ctx.nsolve_total, "sec": sec}

    info = {"tier": "unresolved", "w_cuts": len(ctx.word_cuts), "stab": stab_sz,
            "span": round(max_span, 4), "leaves_done": stats["leaves"],
            "g_splits": stats["g_splits"], "max_gd": stats["max_g_depth"],
            "dfs_nodes": stats["dfs_nodes"], "nsolve": ctx.nsolve_total, "sec": sec}
    if ctx.alarm_G is not None:
        info["alarm_G"] = ctx.alarm_G
    return None, info
