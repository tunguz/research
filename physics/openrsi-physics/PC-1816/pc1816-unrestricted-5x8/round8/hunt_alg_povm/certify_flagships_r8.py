#!/usr/bin/env python3
"""Round 8 exact all-state flagship certificate builder (untrusted generator).

Produces two self-contained, exact, zero-float all-state certificate bundles
(verified over ALL pure/mixed complex two-qutrit states incl. rank-deficient
marginals AND ALL arbitrary finite complex opposing POVMs, with explicit
K == floor(44 / m) for 4 <= m <= 11):

  1. `certs/flagships_zsqrt3_r8.json.gz` (`e57_titov_hybrid_bundle_zsqrt3`,
     verified by `verify_zsqrt3_r8.py` & `independent_verify_zsqrt3_zw_r8.py`):
     Canonical `Stab(Titov-12)` (`|G|=108`) orbits covering:
       - `Cabello-5` (`m=5, K=8, min >= 9`)
       - ALL 7 `F7` drop-1 subsets (`m=6, K=7, min >= 8`: `drop_I3` empty_W + 6 Fourier drops)
       - ALL 17 `Cabello5 + 1` E57 projective extensions (`m=6, K=7, min >= 8`)
       - ALL 12 `Cabello5 + 1T` E57+Titov hybrid extensions (`m=6, K=7, min >= 8`)
       - ALL 12 `4MUB + 1T` Hesse MUB + Titov hybrid extensions (`m=5, K=8, min >= 9`)

  2. `certs/flagships_zsqrt2_r8.json.gz` (`real_zsqrt2_all_state_bundle_r8`,
     verified by `verify_zsqrt2_r8.py` & `independent_verify_zsqrt2_r8.py`):
     Exact `Z[sqrt(2)]^3` real rays with pure `Z^6` dual symmetric matrices `H`:
       - Exact Round 5 `sqrt2_real_ext` `m=6` `4/729` tuple `[3,5,10,14,16,29]` (`empty_W`)
       - Top Round 5 `seed=104` `sqrt2_real_ext` `m=5` (`7/243`) & `m=7` (`6/2187`) (`empty_W`)
       - Live `sqrt2_real_ext` `m=6` `[2,19,34,35,36,37]` (`K=7, min >= 8`)
       - ALL 5 LIVE `Peres-33` `O(3,Z)` orbits across `m=5,6,7` (incl. unique O(3,Z)-invariant
         `m=7` `[0,10,11,12,13,14,15]` `K=6, min >= 7`!)
       - Optional (`--peres33-all`): ALL 1,278 `O(3,Z)` orbits (`23,816/23,816` configs!) of
         `Peres-33` for `m=5,6,7` (`1,273` `empty_W` + `5` live) in `certs/peres33_all_zsqrt2_r8.json.gz`!
       - `Real 5x11` Alice-5 (`m=5, K=8, min >= 9`, over `Z`)
       - Top live `real2_49v` `m=6` `[6,7,22,23,24,25]` (`K=7`) & `m=7` `[1,9,12,22,23,24,25]` (`K=6`)
       - `CK-31` lowest-uncovered `m=5,6,7` tuples (`empty_W`, over `Z`)
       - `YuOh_13_step1` lowest-uncovered `m=5,6,7` tuples (`empty_W`, over `Z`)

Concurrency capped at <= 6 processes.
"""
import argparse
import gzip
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

import clarabel
import numpy as np
import scipy.sparse as sp

R8 = Path(__file__).resolve().parent
ROOT = R8.parents[1]
for _p in (
    str(R8),
    str(ROOT / "round7" / "hybrids"),
    str(ROOT / "round6" / "lib8to11"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
    str(ROOT / "round5" / "proj13"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import verify_zsqrt2_r8 as VZ2  # noqa: E402
import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_engine_r6 as R6E  # noqa: E402
import certify_4_hybrids_r7 as R7C  # noqa: E402
import certify_e57_worker as W  # noqa: E402
import sweep_e57_tier23_fast as T23  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402

DW6 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0])
SOLVED = ("Solved", "AlmostSolved")
S2 = math.sqrt(2.0)


# ====================== PART A: Z[sqrt(-3)] FLAGSHIPS ======================

def _worker_z3(args):
    tag, bt, tt, sz, m, K, w_bud, t_bud, ncap, lsec, max_gd, seed = args
    assert len(bt) + len(tt) == m and K == 44 // m
    t0 = time.time()
    G57 = C.GlobalE57()
    sgr = [G57.bases[b] for b in bt] + [G57.titov_povms[t] for t in tt]
    MC, used, loc_lines, _ = W.build_setting_mc(G57, sgr, n_pool=2400, max_exact=15000, seed=seed)
    cw, init_cuts, bwis, ref_G, max_span = R6E.build_tight_W_cuts_r6(
        G57, sgr, MC, w_budget=w_bud, max_cuts=150, max_active=165, n_rand_harvest=28, seed=seed + 101,
    )
    if cw is not None:
        return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K,
                 "tier": "empty_W", "n_cuts": len(cw["cuts"]), "sec": round(time.time() - t0, 3)},
                {"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": cw})

    F_hi = list(R7C.VORONOI_CANDS[0])
    stab_sz, raw_scuts = T23.compute_stabilizer_voronoi(G57, sgr, F_hi, max_sym=32)
    if stab_sz > 1:
        best_sp = 1e9
        for F_try in R7C.VORONOI_CANDS:
            _, sc_try = T23.compute_stabilizer_voronoi(G57, sgr, F_try, max_sym=32)
            sp_try, _, _ = R6E.widest_pair_in_box([c[1] for c in init_cuts] + [s[2] for s in sc_try])
            if sp_try < best_sp:
                best_sp = sp_try; F_hi = list(F_try); raw_scuts = sc_try

    ctx = R6E.SharedOrbitContext(G57, sgr, MC, used, loc_lines, init_cuts, raw_scuts, K)
    if bwis:
        ctx.add_hot_words(bwis[:80], max_seed_act=55)
    i3 = np.eye(3, dtype=complex) / 3.0
    if E.check_in_W(MC, i3, tol=1e-9)[0]:
        ctx.register_w_witness(i3)
    stats = {"t0": t0, "leaves": 0, "empty_leaves": 0, "clique_leaves": 0, "tree_leaves": 0,
             "g_splits": 0, "max_g_depth": 0, "collapsed": 0, "dfs_nodes": 0}
    spec, tnode = R7C.solve_box_r7(
        ctx, (), (), 0, max_gd, 32, ncap, lsec, t0 + t_bud, stats,
        seed=seed, ref_G_hint=i3, label=f"{tag}_{bt}_{tt}",
        early_s=14, early_d=0.055, prefer_widest=False,
    )
    sec = round(time.time() - t0, 3)
    if isinstance(spec, dict) and spec.get("type") == "empty_W":
        return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K,
                 "tier": "empty_W", "n_cuts": len(spec["cuts"]), "sec": sec},
                {"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": spec})
    if isinstance(spec, tuple) and spec[0] == "ROOT_CLIQUE":
        cobj, nc, ns = R6E._compact_root_clique(ctx, spec[1], spec[2])
        if ns:
            cobj["voronoi_F"] = list(F_hi)
        return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K,
                 "tier": "clique", "n_cuts": nc, "n_sym": ns, "sec": sec},
                {"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": cobj})
    if tnode is not None:
        cobj, n_nodes, n_G, nc, ns, npr = R6E._compact_tree_output(ctx, tnode)
        if ns:
            cobj["voronoi_F"] = list(F_hi)
        return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K,
                 "tier": "tree", "nodes": n_nodes, "nG": n_G, "n_cuts": nc, "n_sym": ns,
                 "n_prunes": npr, "max_gd": stats["max_g_depth"], "sec": sec},
                {"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": cobj})
    return ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "m": m, "K": K,
             "tier": "unresolved", "sec": sec, "leaves": stats["leaves"], "g_splits": stats["g_splits"]}, None)


def build_z3_flagships(procs):
    G57 = C.GlobalE57()
    tgrp = []
    bmap = {frozenset(b): bi for bi, b in enumerate(G57.bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(G57.titov_povms)}
    for rp in G57.g432_rperms:
        bp = tuple(bmap[frozenset(rp[r] for r in bas)] for bas in G57.bases)
        ti = [tmap.get(frozenset(rp[r] for r in tp)) for tp in G57.titov_povms]
        if all(x is not None for x in ti):
            tgrp.append((bp, tuple(ti)))
    assert len(tgrp) == 108

    # Locate F7 bases inside G57
    e57_vecs = [np.asarray(v, dtype=complex) / np.linalg.norm(v) for v in G57.rays_c]
    w3 = np.exp(2j * np.pi / 3.0); zeta = np.exp(1j * np.pi / 3.0)
    F = np.array([[1, 1, 1], [1, w3, w3**2], [1, w3**2, w3]], dtype=complex) / math.sqrt(3.0)
    f7_vecs = [np.eye(3, dtype=complex)] + [(np.diag([1.0, 1.0, zeta**b]) @ F).T for b in range(6)]
    f7_idx = []
    for B in f7_vecs:
        rs = frozenset(next(ri for ri, rv in enumerate(e57_vecs) if abs(abs(np.vdot(rv, B[o])) - 1.0) < 1e-9) for o in range(3))
        f7_idx.append(next(bi for bi, bas in enumerate(G57.bases) if frozenset(bas) == rs))
    assert len(f7_idx) == 7

    hl_set = {tp[0] for tp in G57.titov_povms}
    mub4_idx = sorted(bi for bi, bas in enumerate(G57.bases) if set(bas) <= hl_set)
    cab5_idx = [0, 10, 13, 18, 21]

    raw_specs = [
        ("cabello5_m5", cab5_idx, []),
        ("mubf6_75_m7", [0, 10, 11, 12, 14, 16, 19], []),
    ]
    for di in range(7):
        sub = sorted(f7_idx[k] for k in range(7) if k != di)
        raw_specs.append(("f7_drop1_m6", sub, []))
    for bi in range(22):
        if bi not in cab5_idx:
            raw_specs.append(("cab5_plus1_e57_m6", sorted(cab5_idx + [bi]), []))
    for ti in range(12):
        raw_specs.append(("cab5_plus1T_m6", list(cab5_idx), [ti]))
    for ti in range(12):
        raw_specs.append(("mub4_plus1T_m5", list(mub4_idx), [ti]))

    # Deduplicate by Stab(Titov-12) canonical orbit
    seen = {}
    tasks = []
    cov_map = {}
    for tag, bt, tt in raw_specs:
        orb = {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in tgrp}
        canon = min(orb)
        cov_map.setdefault(tag, set()).add((tuple(bt), tuple(tt)))
        if canon not in seen:
            seen[canon] = (tag, list(canon[0]), list(canon[1]), len(orb))
            m = len(canon[0]) + len(canon[1]); K = 44 // m
            tasks.append((tag, list(canon[0]), list(canon[1]), len(orb), m, K,
                          16.0, 240.0, 16000, 45.0, 4, 700 + len(tasks) * 29))

    print(f"=== Part A: Certifying {len(tasks)} canonical Stab(T12) Z[sqrt(-3)] orbits "
          f"(covering {len(raw_specs)} flagship configs!) on {procs} cores ===", flush=True)
    entries = []; infos = []
    with Pool(min(procs, len(tasks))) as pool:
        for info, ent in pool.imap_unordered(_worker_z3, tasks):
            infos.append(info)
            if ent is not None:
                entries.append(ent)
                print(f"  [Z3 OK] {info['tag']:18s} m={info['m']} K={info['K']} sz={info['orbit_size']:3d} "
                      f"-> {info['tier']:7s} nd={info.get('nodes',0):4d} nG={info.get('nG',0)} "
                      f"cuts={info.get('n_cuts',0):3d} ({info['sec']}s)", flush=True)
            else:
                print(f"  [Z3 FAIL] {info}", flush=True)
    entries.sort(key=lambda e: (e["tag"], e["bases"], e["titov"]))
    op = R8 / "certs" / "flagships_zsqrt3_r8.json.gz"
    buf = gzip.compress(json.dumps({"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": entries},
                                   separators=(",", ":")).encode("utf-8"), compresslevel=9)
    op.write_bytes(buf)
    print(f"WROTE {op.name}: {len(entries)}/{len(tasks)} orbits, {len(buf):,} B", flush=True)
    return infos, len(entries), len(tasks), len(buf)


# ====================== PART B: Z[sqrt(2)] EXACT ENGINE ======================

def float_to_z2(x):
    """Map exact element of {0, +-1, +-sqrt(2), +-2} (or scaled unit ray) to Z[sqrt(2)]."""
    for a in range(-4, 5):
        for b in range(-4, 5):
            if abs(x - (a + b * S2)) < 1e-8:
                return [a, b]
    return None


def unit_ray_to_z2(v):
    """Recover exact Z[sqrt(2)]^3 coordinates for a unit vector from {0, +-1, +-sqrt(2), +-2}^3."""
    vr = np.real(np.asarray(v))
    # Try scaling by first nonzero coordinate or sqrt(k) for k in 1..12
    cands_scale = [math.sqrt(k) for k in (1, 2, 3, 4, 5, 6, 8, 9, 10, 12)]
    nz = [abs(x) for x in vr if abs(x) > 1e-7]
    for c in nz:
        cands_scale.extend([1.0 / c, S2 / c, 2.0 / c])
    for sc in cands_scale:
        w = vr * sc
        conv = [float_to_z2(float(x)) for x in w]
        if all(c is not None for c in conv) and any(c != [0, 0] for c in conv):
            # Verify parallel!
            wf = np.array([c[0] + c[1] * S2 for c in conv], dtype=float)
            wf /= np.linalg.norm(wf)
            if abs(float(np.dot(wf, vr))) > 1.0 - 1e-11:
                g = 0
                for a, b in conv:
                    g = math.gcd(g, math.gcd(abs(a), abs(b)))
                if g > 1:
                    conv = [[a // g, b // g] for a, b in conv]
                return conv
    raise ValueError(f"cannot recover Z[sqrt(2)]^3 vector for {vr}")


def z2_vec_float(v):
    w = np.array([a + b * S2 for a, b in v], dtype=float)
    return w / np.linalg.norm(w)


def round_H_on_planes_z2(Hf, plane_idxs, planes_q, scale):
    """Round real symmetric 3x3 Hf to Z^6 such that H is strictly/weakly PSD on all given planes."""
    hv = [int(round(x * scale)) for x in (Hf[0, 0], Hf[1, 1], Hf[2, 2], Hf[0, 1], Hf[0, 2], Hf[1, 2])]
    # Binary-search minimal nonnegative diagonal shift d*I_3 ensuring psd_plane_z2 on every plane
    def ok(d):
        ht = [hv[0] + d, hv[1] + d, hv[2] + d, hv[3], hv[4], hv[5]]
        return all(VZ2.psd_plane_z2(planes_q[p], ht) for p in plane_idxs)
    if ok(0):
        return hv
    hi = 1
    while not ok(hi):
        hi *= 2
        if hi > max(scale * 16, 10**9):
            return None
    lo = hi // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid + 1
    return [hv[0] + lo, hv[1] + lo, hv[2] + lo, hv[3], hv[4], hv[5]]


def round_H_on_mask_z2(Hf, mk, lines_q, planes_q, nl, scale):
    """Round real symmetric 3x3 Hf to Z^6 with H in C(mk)^* over exact Z[sqrt(2)]."""
    hv = [int(round(x * scale)) for x in (Hf[0, 0], Hf[1, 1], Hf[2, 2], Hf[0, 1], Hf[0, 2], Hf[1, 2])]
    ls = []; ps = []
    x = mk & ((1 << nl) - 1)
    while x:
        lb = x & -x; ls.append(lb.bit_length() - 1); x ^= lb
    x = mk >> nl
    while x:
        lb = x & -x; ps.append(lb.bit_length() - 1); x ^= lb

    def ok(d):
        ht = [hv[0] + d, hv[1] + d, hv[2] + d, hv[3], hv[4], hv[5]]
        for li in ls:
            qa, qb = lines_q[li]
            if not VZ2.z2_ge0(VZ2.dot6_z2(qa, qb, ht)):
                return False
        for pi in ps:
            if not VZ2.psd_plane_z2(planes_q[pi], ht):
                return False
        return True

    if ok(0):
        return hv
    hi = 1
    while not ok(hi):
        hi *= 2
        if hi > max(scale * 16, 10**9):
            return None
    lo = hi // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid + 1
    return [hv[0] + lo, hv[1] + lo, hv[2] + lo, hv[3], hv[4], hv[5]]


def _gcd_h6(hv):
    g = 0
    for x in hv:
        g = math.gcd(g, abs(x))
    return [x // g for x in hv] if g > 1 else hv


def _round_sep_cut_z2(Hf, G_out, pidxs, planes_q, margin=-1e-5):
    mx = float(np.max(np.abs(Hf)))
    if mx <= 1e-10:
        return None
    Hn = Hf / mx
    gv = E.rvec6(G_out)
    for sc in (32, 96, 256, 1024, 4096):
        hi = round_H_on_planes_z2(Hn, pidxs, planes_q, sc)
        if hi is not None:
            hi = _gcd_h6(hi)
            nh = max(abs(x) for x in hi)
            if nh > 0 and float(np.sum(DW6 * np.array(hi, dtype=float) * gv)) < margin * nh:
                return hi
    return None


def solve_empty_W_z2(geo, MC, active_hint=None):
    """Find exact pure-Z^6 `empty_W` Farkas proof for real Z[sqrt(2)] configuration."""
    distinct, sridx, lines_q, lines_inc, planes_q = geo
    nr = len(distinct)
    Pmat = [E.block_matrix6(E.plane_basis_r(z2_vec_float(r))) for r in distinct]

    # Active-set feasibility on MC to get small infeasible subset of words
    if active_hint is None:
        order = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
        active = list(order[:min(24, MC.nw)])
    else:
        active = list(active_hint)
    aset = set(active)

    def solve_sub(wlist):
        wr = []
        tb = 0
        for wi in wlist:
            rm = MC.rset_masks[wi]; rs = []
            x = rm
            while x:
                lb = x & -x; rs.append(lb.bit_length() - 1); x ^= lb
            wr.append(rs); tb += len(rs)
        d = 6; sd = 3
        nvar = d + sd * tb
        rows, cols, vals, b = [], [], [], []
        r = 0
        for k in range(3):
            rows.append(r); cols.append(k); vals.append(1.0)
        b.append(1.0); r += 1
        blk = 0
        for rs in wr:
            for ri in rs:
                Bm = Pmat[ri]; c0 = d + sd * blk
                for i in range(d):
                    for j in range(sd):
                        v = Bm[i, j]
                        if v != 0.0:
                            rows.append(r + i); cols.append(c0 + j); vals.append(v)
                blk += 1
            for i in range(d):
                rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
            r += d
        cones = [clarabel.ZeroConeT(r)]
        for bi in range(tb):
            c0 = d + sd * bi
            for j in range(sd):
                rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
            r += sd; cones.append(clarabel.SecondOrderConeT(sd))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 200
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar), A, np.array(b), cones, st).solve()
        status = str(sol.status).split(".")[-1]
        if status in SOLVED:
            return True, E.rmat6(np.array(sol.x[:d])), None
        if "PrimalInfeasible" in status:
            z = np.array(sol.z[: 1 + d * len(wlist)], dtype=float)
            # Extract per-word dual H_j = rmat6(z_j / DW6); sign so tr(sum H_j) < 0
            Hs = []
            for j in range(len(wlist)):
                zj = z[1 + d*j : 1 + d*(j+1)] / DW6
                Hs.append(E.rmat6(zj))
            # Check orientation: Farkas has sum_{r} H_j|_{r^perp} >= 0 and -sum H_j > 0
            if np.trace(sum(Hs)) > 0:
                Hs = [-H for H in Hs]
            return False, None, Hs
        return None, None, None

    Hs_infeas = None; w_infeas = None
    for _ in range(95):
        ok, G, Hs = solve_sub(active)
        if ok is False and Hs is not None:
            Hs_infeas = Hs; w_infeas = list(active); break
        if ok is None:
            return None
        cone = E.FastCone(MC, G=G.astype(complex), tol=1e-9)
        viol = [wi for wi in range(MC.nw) if wi not in aset and not cone.in_K(MC.rset_masks[wi])][:12]
        if not viol:
            return None  # W is actually nonempty!
        active.extend(viol); aset.update(viol)
    if Hs_infeas is None:
        return None

    # Keep only nonzero-norm cuts
    pairs = [(wi, H) for wi, H in zip(w_infeas, Hs_infeas) if float(np.linalg.norm(H, "fro")) > 1e-9]
    # Normalize max entry to 1
    mx = max(float(np.max(np.abs(H))) for _, H in pairs)
    pairs = [(wi, H / mx) for wi, H in pairs]
    for sc in (64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304):
        cuts = []; M = [0] * 6; ok_all = True
        for wi, H in pairs:
            rw = list(MC.rep_word(wi))
            pidxs = sorted({sridx[x][rw[x]] for x in range(len(sridx))})
            hi = round_H_on_planes_z2(H, pidxs, planes_q, sc)
            if hi is None:
                ok_all = False; break
            if any(x != 0 for x in hi):
                cuts.append([rw, hi])
                for k in range(6): M[k] -= hi[k]
        if ok_all and cuts and VZ2.is_strictly_pd_sylvester(M):
            return {"type": "empty_W", "cuts": cuts}
    return None


def _solve_joint_real_z2(Lvec, Pmat, cut_vecs, bin_masks, nl, nr, g_vecs=()):
    """Check if there exists real sym G >= 0 (Tr G = 1) with Tr(L_k G) >= 0 for all
    word cuts & g_cuts AND G in C(mk_t) for every mk_t in bin_masks.
    If infeasible, returns exact Farkas dual (H_bins, lam_cuts, lam_g)."""
    d = 6; sd = 3
    k_bins = len(bin_masks)
    nc = len(cut_vecs); ngc = len(g_vecs)
    bin_ls = []; bin_ps = []
    tot_L = 0; tot_P = 0
    for mk in bin_masks:
        ls = []; ps = []
        x = mk & ((1 << nl) - 1)
        while x:
            lb = x & -x; ls.append(lb.bit_length() - 1); x ^= lb
        x = mk >> nl
        while x:
            lb = x & -x; ps.append(lb.bit_length() - 1); x ^= lb
        bin_ls.append(ls); bin_ps.append(ps)
        tot_L += len(ls); tot_P += len(ps)
    nvar = d + tot_L + sd * tot_P
    rows, cols, vals, b = [], [], [], []
    r = 0
    for k in range(3):
        rows.append(r); cols.append(k); vals.append(1.0)
    b.append(1.0); r += 1
    off_L = d; off_P = d + tot_L
    cL = 0; cP = 0
    for ti in range(k_bins):
        for g in bin_ls[ti]:
            lv = Lvec[g]
            for i in range(d):
                if lv[i] != 0.0:
                    rows.append(r + i); cols.append(off_L + cL); vals.append(lv[i])
            cL += 1
        for p in bin_ps[ti]:
            Bm = Pmat[p]
            for i in range(d):
                for j in range(sd):
                    v = Bm[i, j]
                    if v != 0.0:
                        rows.append(r + i); cols.append(off_P + sd * cP + j); vals.append(v)
            cP += 1
        for i in range(d):
            rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
        r += d
    cones = [clarabel.ZeroConeT(r)]
    row_cuts = r
    # -tr(L_k G) <= 0  <=>  -(DW6 * cv / nrm) . g + s = 0, s >= 0 (row-normalized for conditioning)
    all_cuts = list(cut_vecs) + list(g_vecs)
    cut_norms = []
    if all_cuts:
        for cv in all_cuts:
            nrm = max(float(np.max(np.abs(cv))), 1.0)
            cut_norms.append(nrm)
            w = DW6 * (cv / nrm)
            for i in range(d):
                if w[i] != 0.0:
                    rows.append(r); cols.append(i); vals.append(-w[i])
            b.append(0.0); r += 1
        cones.append(clarabel.NonnegativeConeT(len(all_cuts)))
    if tot_L:
        for q in range(tot_L):
            rows.append(r + q); cols.append(off_L + q); vals.append(-1.0); b.append(0.0)
        r += tot_L; cones.append(clarabel.NonnegativeConeT(tot_L))
    for q in range(tot_P):
        for j in range(sd):
            rows.append(r + j); cols.append(off_P + sd * q + j); vals.append(-1.0); b.append(0.0)
        r += sd; cones.append(clarabel.SecondOrderConeT(sd))
    # Also enforce G PSD via tiny safety? When k_bins >= 1, G in C(mk) already implies G >= 0!
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 180
    st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9
    sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar), A, np.array(b), cones, st).solve()
    status = str(sol.status).split(".")[-1]
    if status in SOLVED:
        G = E.rmat6(np.array(sol.x[:d]))
        return True, G, None
    if "PrimalInfeasible" in status:
        z = np.array(sol.z, dtype=float)
        Hb = [E.rmat6(z[1 + d*t : 1 + d*(t+1)] / DW6) for t in range(k_bins)]
        lam_all = np.maximum(z[row_cuts : row_cuts + len(all_cuts)], 0.0) if all_cuts else np.zeros(0)
        if all_cuts:
            lam_all = lam_all / np.array(cut_norms, dtype=float)
        lam_c = lam_all[:nc]
        lam_g = lam_all[nc:]
        # Orient sign so H_b in C(mk)^*: Clarabel dual has b^T z = z[0] < 0, A^T z = 0
        # For g column: z[0]*I - sum Hb - sum lam*L = 0 => -(sum Hb + sum lam*L) = -z[0]*I > 0!
        if z[0] > 0:
            Hb = [-H for H in Hb]
        return False, None, (Hb, lam_c, lam_g)
    return True, None, None  # conservative on numerical ambiguity


def build_W_cuts_z2(geo, MC, n_dirs=28, seed=0):
    """Harvest tight exact Z^6 word cuts L_k in K(w_k)^* framing W(MC)."""
    distinct, sridx, lines_q, lines_inc, planes_q = geo
    rng = np.random.default_rng(seed)
    dirs = []
    for i in range(3):
        D = np.zeros((3, 3), dtype=complex); D[i, i] = 1.0
        dirs.append(D); dirs.append(-D)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        D = np.zeros((3, 3), dtype=complex); D[i, j] = D[j, i] = 0.5
        dirs.append(D); dirs.append(-D)
    for _ in range(n_dirs):
        A = rng.normal(size=(3, 3)); D = (A + A.T) / 2.0; D -= np.trace(D) * np.eye(3) / 3.0
        nm = float(np.linalg.norm(D, "fro"))
        if nm > 1e-6:
            dirs.append((D / nm).astype(complex))

    cuts = []; seen_h = set(); act = None; witnesses = []
    for D in dirs:
        r = E.solve_W_active(MC, objective_D=D, init_words=act, max_rounds=35, batch_add=14, tol=1e-9)
        if r["feasible"] is False:
            ew = solve_empty_W_z2(geo, MC, active_hint=r["active"])
            if ew is not None:
                return ew, None, None
            continue
        if r["feasible"] is not True:
            continue
        act = r["active"]
        Gv = np.real(r["G"])
        witnesses.append(Gv)
        # Push slightly outside Gv along D to get supporting word cuts!
        for eps in (0.004, 0.015, 0.045, 0.12):
            Go = Gv + eps * np.real(D)
            Go = (Go + Go.T) / 2.0
            ev = np.linalg.eigvalsh(Go)
            if ev[0] <= 1e-4:
                continue
            Go /= np.trace(Go)
            co = E.FastCone(MC, G=Go.astype(complex), tol=1e-9)
            added_e = 0
            for wi in act:
                if not co.in_K(MC.rset_masks[wi]):
                    okf, Hf = co.dual_separator(MC.rset_masks[wi] << MC.nl)
                    if not okf and Hf is not None:
                        rw = list(MC.rep_word(wi))
                        pidxs = sorted({sridx[x][rw[x]] for x in range(len(sridx))})
                        hi = _round_sep_cut_z2(np.real(Hf), Go, pidxs, planes_q, margin=-1e-5)
                        if hi is not None and tuple(hi) not in seen_h:
                            seen_h.add(tuple(hi)); cuts.append([rw, hi]); added_e += 1
                            if added_e >= 4:
                                break
            if len(cuts) >= 160:
                break
        if len(cuts) >= 160:
            break
    return None, cuts, witnesses


def certify_live_z2(geo, MC, K, t_budget=90.0, node_cap=12000, seed=0):
    """Certify a live real Z[sqrt(2)] configuration for K (min >= K + 1) using
    exact pure-Z^6 dual cuts, clique check, B/F/P tree, and optional G-splits."""
    t0 = time.time(); deadline = t0 + t_budget
    distinct, sridx, lines_q, lines_inc, planes_q = geo
    nr = len(distinct); nl = len(lines_q)
    # Build exact float Lvec / Pmat matching geo's EXACT line & ray order!
    r_floats = [z2_vec_float(r) for r in distinct]
    # Reconstruct exact lines in same order as VZ2.build_local_geometry
    lines_z = []
    for i in range(nr):
        for j in range(i + 1, nr):
            u = VZ2.v_gcd_reduce(VZ2.v_cross(distinct[i], distinct[j]))
            if not any(VZ2.v_parallel(u, p) for p in lines_z):
                lines_z.append(u)
    assert len(lines_z) == nl
    l_floats = [z2_vec_float(u) for u in lines_z]
    Lvec = [E.rvec6(np.outer(v, v)) for v in l_floats]
    Pmat = [E.block_matrix6(E.plane_basis_r(v)) for v in r_floats]

    # Word eligibility bitmasks in geo's EXACT line & ray indexing!
    w_elig = []
    for wi in range(MC.nw):
        rw = MC.rep_word(wi)
        rm = 0
        for x, o in enumerate(rw):
            rm |= 1 << sridx[x][o]
        em = rm << nl
        for li, inc in enumerate(lines_inc):
            if inc & rm:
                em |= 1 << li
        w_elig.append(em)

    ew, cuts, witnesses = build_W_cuts_z2(geo, MC, n_dirs=28, seed=seed)
    if ew is not None:
        return ew
    cut_vecs = [np.array(c[1], dtype=float) for c in cuts]
    seen_cut = {tuple(c[1]) for c in cuts}
    # Separate a witness G against ALL words in MC to add missing supporting cuts
    def sep_G(Gf, max_add=6):
        if Gf is None:
            return 0
        Gf = (Gf + Gf.T) / 2.0
        if np.linalg.eigvalsh(Gf)[0] <= 1e-6:
            return 0
        Gf = Gf / np.trace(Gf)
        co = E.FastCone(MC, G=Gf.astype(complex), tol=1e-9)
        added = 0
        for wi in range(MC.nw):
            if not co.in_K(MC.rset_masks[wi]):
                okf, Hf = co.dual_separator(MC.rset_masks[wi] << MC.nl)
                if not okf and Hf is not None:
                    rw = list(MC.rep_word(wi))
                    pidxs = sorted({sridx[x][rw[x]] for x in range(len(sridx))})
                    hi = _round_sep_cut_z2(np.real(Hf), Gf, pidxs, planes_q, margin=-1e-6)
                    if hi is not None and tuple(hi) not in seen_cut:
                        seen_cut.add(tuple(hi)); cuts.append([rw, hi])
                        cut_vecs.append(np.array(hi, dtype=float)); added += 1
                        if added >= max_add:
                            break
        return added

    def round_dual(bin_masks, dual, g_stack):
        Hb, lam_c, lam_g = dual
        nz_c = [i for i, v in enumerate(lam_c) if v > 1e-11]
        nz_g = [i for i, v in enumerate(lam_g) if v > 1e-11]
        # Scale directly by lambda_min(M_float) so M_int has minimum eigenvalue ~ sc!
        Mf = -sum(Hb)
        for ci in nz_c:
            Mf = Mf - lam_c[ci] * E.rmat6(cut_vecs[ci])
        for gi in nz_g:
            Mf = Mf - lam_g[gi] * E.rmat6(np.array(g_stack[gi], dtype=float))
        lmin = float(np.linalg.eigvalsh(0.5 * (Mf + Mf.T))[0])
        if lmin <= 1e-10:
            return None
        Hbn = [H / lmin for H in Hb]
        lcn = {ci: float(lam_c[ci]) / lmin for ci in nz_c}
        lgn = {gi: float(lam_g[gi]) / lmin for gi in nz_g}
        # Estimate rounding error floor from active cut norms to skip doomed tiny scales
        err_est = sum(max(abs(x) for x in cuts[ci][1]) for ci in nz_c) + sum(max(abs(x) for x in g_stack[gi]) for gi in nz_g)
        sc0 = max(32, int(err_est * 0.6))
        scales = [sc for sc in (32, 128, 512, 2048, 8192, 32768, 131072, 524288, 2097152, 8388608, 33554432) if sc >= sc0 // 4]
        if not scales:
            scales = [33554432, 134217728]
        for sc in scales:
            Hs_i = []; ok = True; M = [0] * 6
            for mk, H in zip(bin_masks, Hbn):
                hi = round_H_on_mask_z2(H, mk, lines_q, planes_q, nl, sc)
                if hi is None:
                    ok = False; break
                Hs_i.append(hi)
                for k in range(6): M[k] -= hi[k]
            if not ok:
                continue
            cp = []
            for ci in nz_c:
                cc = int(round(lcn[ci] * sc))
                if cc > 0:
                    cp.append([ci, cc])
                    ch = cuts[ci][1]
                    for k in range(6): M[k] -= cc * ch[k]
            gp = []
            for gi in nz_g:
                gc = int(round(lgn[gi] * sc))
                if gc > 0:
                    gp.append([gi, gc])
                    gh = g_stack[gi]
                    for k in range(6): M[k] -= gc * gh[k]
            if VZ2.is_strictly_pd_sylvester(M):
                return Hs_i, cp, gp
        return None

    def check_tuple_exact(bms, g_stack, need_round=True):
        gv = [np.array(g, dtype=float) for g in g_stack]
        for _ in range(3):
            feas, Gw, dual = _solve_joint_real_z2(Lvec, Pmat, cut_vecs, bms, nl, nr, gv)
            if not feas and dual is not None:
                if not need_round:
                    return False, None, dual
                rd = round_dual(bms, dual, g_stack)
                if rd is not None:
                    return False, None, rd
                return True, Gw, None
            if Gw is not None and len(cuts) < 280 and sep_G(Gw, max_add=5) > 0:
                continue
            return True, Gw, None
        return True, None, None

    # Try root (K+1)-clique first!
    i3 = np.eye(3, dtype=complex) / 3.0
    cone_I = E.FastCone(MC, G=i3, tol=1e-9)
    hard_ord = sorted(range(MC.nw), key=lambda w: (w_elig[w].bit_count(), w))
    clq = E.find_clique(MC, cone_I, hard_ord[:min(MC.nw, 70)], K + 1, budget=12000)
    if len(clq) == K + 1:
        ok_cl = True; pairs = []
        for i in range(K + 1):
            for j in range(i + 1, K + 1):
                pmk = w_elig[clq[i]] & w_elig[clq[j]]
                f, _, rd = check_tuple_exact((pmk,), (), need_round=True)
                if f or rd is None:
                    ok_cl = False; break
                Hs_i, cp, _ = rd
                pairs.append([i, j, Hs_i[0], cp])
            if not ok_cl:
                break
        if ok_cl:
            # Compact cuts
            used_c = sorted({ci for _, _, _, cp in pairs for ci, _ in cp})
            cmap = {old: new for new, old in enumerate(used_c)}
            pairs_c = [[i, j, h, [[cmap[ci], cc] for ci, cc in cp]] for i, j, h, cp in pairs]
            return {
                "type": "clique", "K": K,
                "words": [list(MC.rep_word(w)) for w in clq],
                "cuts": [cuts[ci] for ci in used_c],
                "pairs": pairs_c,
            }

    # Build B/F/P tree with optional recursive G-splits!
    prunes = []; p_map = {}
    used_words = []; w_map = {}
    def get_wi(orig_w):
        if orig_w not in w_map:
            w_map[orig_w] = len(used_words); used_words.append(orig_w)
        return w_map[orig_w]

    def add_prune(bms, Hs_i, cp, gp):
        pk = (tuple(bms), tuple(tuple(h) for h in Hs_i), tuple((a, b) for a, b in cp))
        pid = p_map.get(pk)
        if pid is None:
            pid = len(prunes); p_map[pk] = pid
            prunes.append([list(bms), Hs_i, cp])
        return (["P", pid, gp] if gp else ["P", pid])

    def seed_S(Gc, sd):
        cg = E.FastCone(MC, G=(Gc * 3.0).astype(complex), tol=1e-9)
        best_S = None; best_k = (999999, 999999)
        rng_l = np.random.default_rng(sd)
        for ri in range(4):
            sw = (hard_ord[:K + 4] if ri == 0 else [hard_ord[int(x)] for x in rng_l.choice(min(MC.nw, 900), size=min(K + 5, MC.nw), replace=False)])
            ok, Sr, nd = RK.refute_kpart(MC, cg, K=K, seed_wis=sw, max_steps=38, node_cap=10000, time_cap=1.5)
            if ok and Sr and (nd, len(Sr)) < best_k:
                best_k = (nd, len(Sr)); best_S = list(Sr)
                if nd <= 18:
                    break
        return best_S or list(hard_ord[:K + 5])

    def solve_box(g_stack, G_c, depth, max_gd, lsec):
        if time.time() > deadline:
            return None
        S = seed_S(G_c, seed + depth * 97)
        Sset = set(S)
        box_cache = {}
        box_prunes = []  # (sorted_pmasks, pnode)
        ldead = deadline if depth >= max_gd else min(deadline, time.time() + lsec)
        last_gw = None; split_w = None

        def check_bins(bins):
            # Reuse cached subset prunes
            for pm, pnd in box_prunes:
                if VZ2.match_subseteq(pm, bins):
                    return False, None, pnd
            key = tuple(sorted(bins))
            if key in box_cache:
                return box_cache[key]
            # Check singletons first, then pairs, then full tuple!
            for b in bins:
                if b == 0:
                    rd = ([[-1, -1, -1, 0, 0, 0]], [], [])
                    pnd = add_prune([0], rd[0], rd[1], rd[2])
                    box_prunes.append(([0], pnd)); box_cache[key] = (False, None, pnd)
                    return False, None, pnd
            if len(bins) >= 2:
                for b in bins:
                    f1, _, rd1 = check_tuple_exact((b,), g_stack, need_round=True)
                    if not f1 and rd1 is not None:
                        pnd = add_prune([b], rd1[0], rd1[1], rd1[2])
                        box_prunes.append(([b], pnd)); box_cache[key] = (False, None, pnd)
                        return False, None, pnd
            if len(bins) >= 3:
                for i in range(len(bins)):
                    for j in range(i + 1, len(bins)):
                        f2, _, rd2 = check_tuple_exact((bins[i], bins[j]), g_stack, need_round=True)
                        if not f2 and rd2 is not None:
                            pnd = add_prune([bins[i], bins[j]], rd2[0], rd2[1], rd2[2])
                            box_prunes.append(([bins[i], bins[j]], pnd)); box_cache[key] = (False, None, pnd)
                            return False, None, pnd
            ff, gw, rdf = check_tuple_exact(tuple(bins), g_stack, need_round=True)
            if not ff and rdf is not None:
                # Try minimizing bin subset
                cur = list(bins); cur_rd = rdf
                for ri in range(len(cur) - 1, -1, -1):
                    if len(cur) <= 1:
                        break
                    tr = cur[:ri] + cur[ri + 1:]
                    ft, _, rdt = check_tuple_exact(tuple(tr), g_stack, need_round=True)
                    if not ft and rdt is not None:
                        cur = tr; cur_rd = rdt
                pnd = add_prune(cur, cur_rd[0], cur_rd[1], cur_rd[2])
                if len(box_prunes) < 400:
                    box_prunes.append((cur, pnd))
                box_cache[key] = (False, None, pnd)
                return False, None, pnd
            box_cache[key] = (True, gw, None)
            return True, gw, None

        for step in range(28):
            if time.time() > ldead:
                break
            nd_cnt = [0]; sat_info = [None]; aborted = [False]
            def dfs(placed, bins):
                if aborted[0] or sat_info[0] is not None:
                    return None
                nd_cnt[0] += 1
                if nd_cnt[0] > node_cap or time.time() > ldead:
                    aborted[0] = True; return None
                if bins:
                    f, gw, pnd = check_bins(bins)
                    if not f:
                        return pnd
                # Check forced F-word
                for wi in S:
                    if not ((placed >> wi) & 1):
                        ew = w_elig[wi]
                        for r, b in enumerate(bins):
                            if (b & ~ew) == 0:
                                sub = dfs(placed | (1 << wi), bins)
                                return (["F", get_wi(wi), r, sub] if sub is not None else None)
                rem = [wi for wi in S if not ((placed >> wi) & 1)]
                if not rem:
                    f, gw, pnd = check_bins(bins)
                    if not f:
                        return pnd
                    sat_info[0] = (bins, gw); return None
                # MRV: pick word with smallest max intersection with existing bins
                if not bins:
                    pick = rem[0]
                else:
                    pick = min(rem[:24], key=lambda w: (sum((b & w_elig[w]).bit_count() for b in bins), w_elig[w].bit_count()))
                ew = w_elig[pick]; np_m = placed | (1 << pick)
                subs = []
                for r in range(len(bins)):
                    ch = dfs(np_m, bins[:r] + (bins[r] & ew,) + bins[r + 1:])
                    if ch is None:
                        return None
                    subs.append(ch)
                if len(bins) < K:
                    ch = dfs(np_m, bins + (ew,))
                    if ch is None:
                        return None
                    subs.append(ch)
                return ["B", get_wi(pick), subs]

            res_t = dfs(0, ())
            if res_t is not None:
                return res_t
            if aborted[0] or sat_info[0] is None:
                break
            lbins, gw = sat_info[0]
            if gw is not None:
                last_gw = gw
                dist = float(np.linalg.norm(gw - G_c, "fro"))
                if dist > 0.015 and (split_w is None or dist > float(np.linalg.norm(split_w - G_c, "fro"))):
                    split_w = gw
                if depth < max_gd and dist > 0.045 and step >= 10:
                    break
            if len(S) >= 38:
                break
            # Add best conflict word at gw
            lG = gw if gw is not None else G_c
            cg = E.FastCone(MC, G=(lG * 3.0).astype(complex), tol=1e-9)
            cands = sorted((w for w in hard_ord[:1200] if w not in Sset),
                           key=lambda w: sum((b & w_elig[w]).bit_count() for b in lbins))[:40]
            bwi = None; bsc = (999, 999999)
            for w in cands:
                ew = w_elig[w]; okb = 0; tp = 0
                for b in lbins:
                    it = b & ew
                    if it and cg.feasible(it):
                        okb += 1; tp += it.bit_count()
                if (okb, tp) < bsc:
                    bsc = (okb, tp); bwi = w
                    if okb == 0: break
            if bwi is None:
                break
            S.insert(0, bwi); Sset.add(bwi)

        if depth >= max_gd or time.time() > deadline:
            return None
        cw = split_w if split_w is not None else last_gw
        if cw is None or float(np.linalg.norm(cw - G_c, "fro")) < 0.005:
            return None
        # Bisecting real symmetric L_z6: Tr(L (cw - mid)) > 0, Tr(L (G_c - mid)) < 0
        diff = cw - G_c; mid = 0.5 * (cw + G_c)
        L_f = diff - float(np.trace(diff @ mid)) * np.eye(3)
        mx = float(np.max(np.abs(L_f)))
        if mx < 1e-10:
            return None
        L_z6 = [int(round(x * 32 / mx)) for x in (L_f[0, 0], L_f[1, 1], L_f[2, 2], L_f[0, 1], L_f[0, 2], L_f[1, 2])]
        if not any(x != 0 for x in L_z6):
            return None
        neg_L = [-x for x in L_z6]
        rn = solve_box(g_stack + (neg_L,), G_c, depth + 1, max_gd, lsec)
        if rn is None:
            return None
        ln = solve_box(g_stack + (L_z6,), cw, depth + 1, max_gd, lsec)
        if ln is None:
            return None
        return ["G", L_z6, ln, rn]

    tnode = solve_box((), np.eye(3) / 3.0, 0, 4, min(t_budget * 0.45, 70.0))
    if tnode is None:
        return None

    # Compact referenced words, prunes, and cuts!
    used_p = set(); used_w = set()
    stk = [tnode]
    while stk:
        x = stk.pop()
        if x[0] == "P": used_p.add(x[1])
        elif x[0] == "G": stk.append(x[2]); stk.append(x[3])
        elif x[0] == "F": used_w.add(x[1]); stk.append(x[3])
        elif x[0] == "B": used_w.add(x[1]); stk.extend(x[2])
    up_l = sorted(used_p); pmap = {o: n for n, o in enumerate(up_l)}
    uw_l = sorted(used_w); wmap = {o: n for n, o in enumerate(uw_l)}
    used_c = sorted({ci for o in up_l for ci, _ in prunes[o][2]})
    cmap = {o: n for n, o in enumerate(used_c)}

    def remap(nd):
        if nd[0] == "P":
            return (["P", pmap[nd[1]], nd[2]] if len(nd) == 3 else ["P", pmap[nd[1]]])
        if nd[0] == "G":
            return ["G", nd[1], remap(nd[2]), remap(nd[3])]
        if nd[0] == "F":
            return ["F", wmap[nd[1]], nd[2], remap(nd[3])]
        return ["B", wmap[nd[1]], [remap(ch) for ch in nd[2]]]

    return {
        "type": "tree", "K": K,
        "words": [list(MC.rep_word(used_words[o])) for o in uw_l],
        "cuts": [cuts[ci] for ci in used_c],
        "prunes": [[prunes[o][0], prunes[o][1], [[cmap[ci], cc] for ci, cc in prunes[o][2]]] for o in up_l],
        "tree": remap(tnode),
    }


def _worker_z2(args):
    name, lib, m, K, settings_z2, t_bud, seed, empty_only = args
    t0 = time.time()
    geo = VZ2.build_local_geometry(settings_z2, need_lines=(not empty_only))
    distinct, sridx, _, _, _ = geo
    dvecs = [z2_vec_float(r).astype(complex) for r in distinct]
    masks, _ = E.compute_minimal_rayset_masks(sridx)
    MC = E.MinConfig(dvecs, sridx, rset_masks=masks, is_complete=True, tol=1e-9)
    pr = solve_empty_W_z2(geo, MC)
    if pr is None and not empty_only:
        pr = certify_live_z2(geo, MC, K, t_budget=t_bud, node_cap=14000, seed=seed)
    sec = round(time.time() - t0, 3)
    if pr is None:
        return ({"name": name, "library": lib, "m": m, "K": K, "status": "unresolved", "sec": sec}, None)
    st = VZ2.verify_proof(geo, K, pr)
    ent = {"name": name, "library": lib, "m": m, "K": K, "settings_z2": settings_z2, "proof": pr}
    return ({"name": name, "library": lib, "m": m, "K": K, "status": "ok", "sec": sec, **st}, ent)


def build_z2_flagships(procs, peres33_all=False):
    # Reconstruct exact Z[sqrt(2)] libraries matching hunt_p12_real_ks_r8.py!
    V_s2e, b_s2e, _, _, _ = HAG.build_alphabet_library([0, 1, -1, S2, -S2, 2, -2])
    def s2_bases_z2(V, bs, tup):
        return [[unit_ray_to_z2(V[r]) for r in bs[bi]] for bi in tup]

    p33_raw = []
    for p in set(itertools.permutations([1, 0, 0])): p33_raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])): p33_raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * S2])): p33_raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * S2])): p33_raw.append(p)
    V_p33 = HAG.dedup_rays(p33_raw); b_p33, _, _, _ = HAG.bases_from_rays(V_p33)

    V_r2, b_r2, _, _, _ = HAG.build_alphabet_library([0, 1, -1, 2, -2])
    rg = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text())
    r511_a_z2 = [[[[int(c), 0] for c in o["vector"]] for o in s] for s in rg["alice"]]

    ck31_int = [
        (0,0,1),(0,1,-2),(0,1,-1),(0,1,0),(0,1,1),(0,1,2),(0,2,-1),(0,2,1),
        (1,-2,-1),(1,-2,0),(1,-2,1),(1,-1,-2),(1,-1,-1),(1,-1,0),(1,-1,1),(1,-1,2),
        (1,0,-2),(1,0,-1),(1,0,0),(1,0,1),(1,0,2),(1,1,-2),(1,1,-1),(1,1,0),
        (1,1,1),(1,1,2),(2,0,-1),(2,0,1),(2,1,-1),(2,1,0),(2,1,1),
    ]
    V_ck = HAG.dedup_rays(ck31_int); b_ck, _, _, _ = HAG.bases_from_rays(V_ck)

    # Pull lowest-uncovered CK_31 and YuOh_13_step1 tuples from hunt_p12_real_ks_r8.jsonl
    p12_rows = [json.loads(l) for l in open(R8 / "results" / "hunt_p12_real_ks_r8.jsonl")]
    ck_tops = {}
    for m in (5, 6, 7):
        sub = [r for r in p12_rows if r["library"] == "CK_31" and r["m"] == m]
        sub.sort(key=lambda r: (r["proj_uncov_hint"], r["tuple"]))
        ck_tops[m] = sub[0]["tuple"]

    V_yo13 = HAG.dedup_rays(list(itertools.product([-1, 0, 1], repeat=3)))
    raw_yo = list(V_yo13)
    G_yo = np.abs(V_yo13 @ V_yo13.conj().T)
    for i in range(len(V_yo13)):
        for j in range(i + 1, len(V_yo13)):
            if G_yo[i, j] < 1e-8:
                raw_yo.append(np.cross(V_yo13[i], V_yo13[j]))
    V_yo25 = HAG.dedup_rays(raw_yo); b_yo25, _, _, _ = HAG.bases_from_rays(V_yo25)
    yo_tops = {}
    for m in (5, 6, 7):
        sub = [r for r in p12_rows if r["library"] == "YuOh_13_step1" and r["m"] == m]
        sub.sort(key=lambda r: (r["proj_uncov_hint"], r["tuple"]))
        yo_tops[m] = sub[0]["tuple"]

    tasks = [
        # Priority #1 exact 4/729 & R5 seed=104 bests + live sqrt2_real_ext
        ("sqrt2_real_ext_m6_r5_4of729", "sqrt2_real_ext", 6, 7, s2_bases_z2(V_s2e, b_s2e, [3, 5, 10, 14, 16, 29]), 30.0, 1, False),
        ("sqrt2_real_ext_m5_r5_7of243", "sqrt2_real_ext", 5, 8, s2_bases_z2(V_s2e, b_s2e, [3, 10, 16, 28, 32]), 30.0, 2, False),
        ("sqrt2_real_ext_m7_r5_6of2187", "sqrt2_real_ext", 7, 6, s2_bases_z2(V_s2e, b_s2e, [0, 4, 6, 10, 14, 21, 29]), 30.0, 3, False),
        ("sqrt2_real_ext_m6_live_2_19_34_35_36_37", "sqrt2_real_ext", 6, 7, s2_bases_z2(V_s2e, b_s2e, [2, 19, 34, 35, 36, 37]), 120.0, 4, False),
        # Peres-33 ALL 5 live O(3,Z) orbits (incl. unique O(3,Z)-invariant m=7!)
        ("peres33_m6_live_2_3_5_6_8_9", "Peres_33", 6, 7, s2_bases_z2(V_p33, b_p33, [2, 3, 5, 6, 8, 9]), 60.0, 10, False),
        ("peres33_m7_live_0_2_3_5_6_8_9", "Peres_33", 7, 6, s2_bases_z2(V_p33, b_p33, [0, 2, 3, 5, 6, 8, 9]), 60.0, 11, False),
        ("peres33_m7_live_1_2_3_5_6_8_9", "Peres_33", 7, 6, s2_bases_z2(V_p33, b_p33, [1, 2, 3, 5, 6, 8, 9]), 60.0, 12, False),
        ("peres33_m7_live_2_3_5_6_8_9_10", "Peres_33", 7, 6, s2_bases_z2(V_p33, b_p33, [2, 3, 5, 6, 8, 9, 10]), 90.0, 13, False),
        ("peres33_m7_live_0_10_11_12_13_14_15", "Peres_33", 7, 6, s2_bases_z2(V_p33, b_p33, [0, 10, 11, 12, 13, 14, 15]), 320.0, 14, False),
        # Real 5x11 Alice-5 + live real2_49v m=6,7
        ("real5x11_alice5_m5", "real2_49v", 5, 8, r511_a_z2, 90.0, 20, False),
        ("real2_m6_live_6_7_22_23_24_25", "real2_49v", 6, 7, s2_bases_z2(V_r2, b_r2, [6, 7, 22, 23, 24, 25]), 120.0, 21, False),
        ("real2_m7_live_1_9_12_22_23_24_25", "real2_49v", 7, 6, s2_bases_z2(V_r2, b_r2, [1, 9, 12, 22, 23, 24, 25]), 140.0, 22, False),
        # CK-31 & YuOh-13 lowest-uncovered m=5,6,7
        ("ck31_m5_top_uncov", "CK_31", 5, 8, s2_bases_z2(V_ck, b_ck, ck_tops[5]), 30.0, 30, False),
        ("ck31_m6_top_uncov", "CK_31", 6, 7, s2_bases_z2(V_ck, b_ck, ck_tops[6]), 30.0, 31, False),
        ("ck31_m7_top_uncov", "CK_31", 7, 6, s2_bases_z2(V_ck, b_ck, ck_tops[7]), 30.0, 32, False),
        ("yuoh25_m5_top_uncov", "YuOh_13_step1", 5, 8, s2_bases_z2(V_yo25, b_yo25, yo_tops[5]), 30.0, 40, False),
        ("yuoh25_m6_top_uncov", "YuOh_13_step1", 6, 7, s2_bases_z2(V_yo25, b_yo25, yo_tops[6]), 30.0, 41, False),
        ("yuoh25_m7_top_uncov", "YuOh_13_step1", 7, 6, s2_bases_z2(V_yo25, b_yo25, yo_tops[7]), 30.0, 42, False),
    ]
    print(f"=== Part B: Certifying {len(tasks)} flagship Z[sqrt(2)] / Z configs on {procs} cores ===", flush=True)
    entries = []; infos = []
    with Pool(min(procs, len(tasks))) as pool:
        for info, ent in pool.imap_unordered(_worker_z2, tasks):
            infos.append(info)
            if ent is not None:
                entries.append(ent)
                print(f"  [Z2 OK] {info['name']:40s} m={info['m']} K={info['K']} -> {info['type']:7s} "
                      f"nd={info.get('nodes',0):4d} nG={info.get('nG',0)} cuts={info.get('n_cuts',0):3d} ({info['sec']}s)", flush=True)
            else:
                print(f"  [Z2 FAIL] {info}", flush=True)
    entries.sort(key=lambda e: e["name"])
    op = R8 / "certs" / "flagships_zsqrt2_r8.json.gz"
    buf = gzip.compress(json.dumps({"kind": "real_zsqrt2_all_state_bundle_r8", "entries": entries},
                                   separators=(",", ":")).encode("utf-8"), compresslevel=9)
    op.write_bytes(buf)
    print(f"WROTE {op.name}: {len(entries)}/{len(tasks)} entries, {len(buf):,} B", flush=True)

    p33_meta = None
    if peres33_all:
        # Certify ALL 1,273 empty_W Peres-33 O(3,Z) orbits across m=5,6,7!
        live_tups = {
            (2, 3, 5, 6, 8, 9),
            (0, 2, 3, 5, 6, 8, 9), (1, 2, 3, 5, 6, 8, 9),
            (2, 3, 5, 6, 8, 9, 10), (0, 10, 11, 12, 13, 14, 15),
        }
        p33_tasks = []
        for r in p12_rows:
            if r["library"] == "Peres_33":
                t = tuple(r["tuple"])
                if t in live_tups:
                    continue
                m = r["m"]; K = 44 // m
                nm = f"peres33_m{m}_emp_{'_'.join(map(str, t))}"
                p33_tasks.append((nm, "Peres_33", m, K, s2_bases_z2(V_p33, b_p33, t), 15.0, 500 + len(p33_tasks), True))
        print(f"=== Part B2: Certifying ALL {len(p33_tasks)} empty_W Peres-33 O(3,Z) orbits on {procs} cores ===", flush=True)
        p_ents = []; p_fail = 0; tp = time.time()
        with Pool(procs) as pool:
            for i, (info, ent) in enumerate(pool.imap_unordered(_worker_z2, p33_tasks, chunksize=8), 1):
                if ent is not None:
                    p_ents.append(ent)
                else:
                    p_fail += 1
                if i % 300 == 0 or i == len(p33_tasks):
                    print(f"  [Peres33 empty_W] {i}/{len(p33_tasks)} ok={len(p_ents)} fail={p_fail} ({time.time()-tp:.1f}s)", flush=True)
        p_ents.sort(key=lambda e: e["name"])
        op2 = R8 / "certs" / "peres33_emptyw_zsqrt2_r8.json.gz"
        buf2 = gzip.compress(json.dumps({"kind": "real_zsqrt2_all_state_bundle_r8", "entries": p_ents},
                                        separators=(",", ":")).encode("utf-8"), compresslevel=9)
        op2.write_bytes(buf2)
        p33_meta = {"file": op2.name, "certified": len(p_ents), "target": len(p33_tasks), "failed": p_fail, "gz_bytes": len(buf2)}
        print(f"WROTE {op2.name}: {len(p_ents)}/{len(p33_tasks)} empty_W orbits, {len(buf2):,} B", flush=True)

    return infos, len(entries), len(tasks), len(buf), p33_meta


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    ap.add_argument("--peres33-all", action="store_true")
    ap.add_argument("--only-z2", action="store_true")
    ap.add_argument("--only-z3", action="store_true")
    args = ap.parse_args()
    assert 1 <= args.procs <= 6
    t0 = time.time()
    log = {}
    if not args.only_z2:
        z3_inf, z3_ok, z3_tot, z3_b = build_z3_flagships(args.procs)
        log["zsqrt3"] = {"ok": z3_ok, "total": z3_tot, "gz_bytes": z3_b, "entries": z3_inf}
    if not args.only_z3:
        z2_inf, z2_ok, z2_tot, z2_b, p33_m = build_z2_flagships(args.procs, peres33_all=args.peres33_all)
        log["zsqrt2"] = {"ok": z2_ok, "total": z2_tot, "gz_bytes": z2_b, "entries": z2_inf, "peres33_emptyw": p33_m}
    log["elapsed_sec"] = round(time.time() - t0, 2)
    op = R8 / "results" / "certify_flagships_r8.json"
    if op.exists() and (args.only_z2 or args.only_z3):
        prev = json.loads(op.read_text(encoding="utf-8"))
        prev.update(log); log = prev
    op.write_text(json.dumps(log, indent=2) + "\n", encoding="utf-8")
    print(f"DONE certify_flagships_r8 in {log['elapsed_sec']}s -> {op.name}", flush=True)


if __name__ == "__main__":
    main()
