#!/usr/bin/env python3
"""Resumable parallel exact pure-Z (Z^6) all-state certifier for ALL remaining
`real2` ({0, +-1, +-2}^3 \\ {0}: 49 rays, 26 projective bases, O(3,Z) order 24)
orbits from `round4/lib8to11/results/real2_orbits.jsonl`, strictly disjoint from
Round 4's exact `real2` certificates (`real9`, `real9_ext10`, `real9_ext11`).

Soundness over ALL COMPLEX two-qutrit states and finite complex POVMs holds by
real-part projection R_{y,b} = (F_{y,b} + F_{y,b}^*)/2 (since every fixed ray is real).

Outputs sharded bundles `certs/real2_r6_sXX.json.gz` (<= 8.8 MiB each), directly
verified by standalone stdlib `verify_real2_z_r6.py` (Sylvester minors AND Fraction LDL^T).
"""
import argparse
import glob
import gzip
import json
import math
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
import scipy.optimize as opt
import scipy.sparse as sp

R6 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R6))
R4 = os.path.join(ROOT, "round4", "lib8to11")
for _p in (R6, R4):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import verify_real2_z_r6 as VR  # noqa: E402

DW6 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0], dtype=float)
SOLVED = {"Solved", "AlmostSolved"}
INFEAS = {"PrimalInfeasible", "AlmostPrimalInfeasible"}
S2 = math.sqrt(2.0)

# 6-vec -> 3x3 real symmetric PSD triangle cone encoding
_TRI3 = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
_R6_TO_TRI3 = np.zeros((6, 6), dtype=float)
_R6_TO_TRI3[0, 0] = 1.0
_R6_TO_TRI3[1, 2] = 1.0
_R6_TO_TRI3[2, 5] = 1.0
_R6_TO_TRI3[3, 1] = S2
_R6_TO_TRI3[4, 3] = S2
_R6_TO_TRI3[5, 4] = S2


def rmat6(v):
    return np.array([[v[0], v[3], v[4]], [v[3], v[1], v[5]], [v[4], v[5], v[2]]], dtype=float)


def rvec6(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     0.5 * (M[0, 1].real + M[1, 0].real),
                     0.5 * (M[0, 2].real + M[2, 0].real),
                     0.5 * (M[1, 2].real + M[2, 1].real)], dtype=float)


def gcd_red(v):
    g = 0
    for x in v:
        g = math.gcd(g, abs(x))
    return [x // g for x in v] if g > 1 else list(v)


def is_psd_float6(hi):
    return float(np.linalg.eigvalsh(rmat6(np.array(hi, dtype=float)))[0]) >= -1e-12


def round_z6_bump(hv_n, S, plane_uvs, line_vecs=()):
    hi = [int(round(S * float(hv_n[t]))) for t in range(6)]
    bump = 0
    for lv in line_vecs:
        val = VR.quad(lv, hi)
        if val < 0:
            den = lv[0]*lv[0] + lv[1]*lv[1] + lv[2]*lv[2]
            bn = (-val + den - 1) // den
            if bn > bump:
                bump = bn
    if bump:
        hi[0] += bump; hi[1] += bump; hi[2] += bump
    if plane_uvs:
        def ok(h):
            return all(VR.psd_plane(uv, h) for uv in plane_uvs)
        if not ok(hi):
            lo, hb = 0, max(8, bump + 8)
            while not ok([hi[0]+hb, hi[1]+hb, hi[2]+hb, hi[3], hi[4], hi[5]]):
                hb *= 2
                if hb > S * 8:
                    return None
            while lo + 1 < hb:
                mid = (lo + hb) // 2
                if ok([hi[0]+mid, hi[1]+mid, hi[2]+mid, hi[3], hi[4], hi[5]]):
                    hb = mid
                else:
                    lo = mid
            hi = [hi[0]+hb, hi[1]+hb, hi[2]+hb, hi[3], hi[4], hi[5]]
    return hi


def build_W_socp6(Pmat, word_grays):
    d, sd = 6, 3
    tot_p = sum(len(gs) for gs in word_grays)
    nvar = d + sd * tot_p
    rows, cols, vals, b = [], [], [], []
    r = 0
    for i in range(3):
        rows.append(r); cols.append(i); vals.append(1.0)
    b.append(1.0); r += 1
    wrow0 = r
    po = d
    for gs in word_grays:
        for gri in gs:
            Pm = Pmat[gri]; ni, nj = np.nonzero(Pm)
            for ii, jj in zip(ni, nj):
                rows.append(r + int(ii)); cols.append(po + int(jj)); vals.append(float(Pm[ii, jj]))
            po += sd
        for i in range(d):
            rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
        r += d
    cones = [clarabel.ZeroConeT(r)]
    po = d
    for _ in range(tot_p):
        for jj in range(sd):
            rows.append(r + jj); cols.append(po + jj); vals.append(-1.0); b.append(0.0)
        po += sd; r += sd; cones.append(clarabel.SecondOrderConeT(sd))
    return (sp.csc_matrix((nvar, nvar)),
            sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
            np.array(b), cones, wrow0, nvar)


def combine_cuts_pd6(cut_his, scales=(256, 4096, 65536, 1048576, 16777216, 268435456)):
    nc = len(cut_his)
    if nc == 0:
        return None
    raw = np.array([DW6 * np.array(h, dtype=float) for h in cut_his], dtype=float)
    sc = np.maximum(np.linalg.norm(raw, axis=1), 1.0)
    cf = raw / sc[:, None]
    nvar = 6
    rows, cols, vals, b = [], [], [], []
    for i in range(3):
        rows.append(0); cols.append(i); vals.append(1.0)
    b.append(1.0)
    r = 1
    for j in range(nc):
        for k in range(6):
            v = float(cf[j, k])
            if v != 0.0:
                rows.append(r + j); cols.append(k); vals.append(-v)
        b.append(0.0)
    r += nc
    for ti in range(6):
        for k in range(6):
            v = float(_R6_TO_TRI3[k, ti])
            if v != 0.0:
                rows.append(r + ti); cols.append(k); vals.append(-v)
        b.append(0.0)
    r += 6
    cones = [clarabel.ZeroConeT(1), clarabel.NonnegativeConeT(nc), clarabel.PSDTriangleConeT(3)]
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
        sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
        np.array(b), cones, st
    ).solve()
    if str(sol.status).split(".")[-1] not in INFEAS:
        return None
    z = np.maximum(0.0, np.array(sol.z[1:1 + nc])) / sc
    if float(np.max(z)) <= 0:
        z = np.maximum(0.0, -np.array(sol.z[1:1 + nc])) / sc
    mx = float(np.max(z * np.maximum(1.0, np.linalg.norm(np.array(cut_his, dtype=float), axis=1))))
    if mx <= 1e-30:
        return None
    zn = z / mx
    for S in scales:
        M = [0] * 6; pairs = []
        for j in range(nc):
            cj = int(round(S * float(zn[j])))
            if cj > 0:
                pairs.append((j, cj))
                ch = cut_his[j]
                for t in range(6):
                    M[t] -= cj * ch[t]
        if pairs and VR.is_pd_sylvester(M):
            g = 0
            for _, cj in pairs:
                g = math.gcd(g, cj)
            if g > 1:
                pairs = [(j, cj // g) for j, cj in pairs]
            return pairs
    return None


def sample_mc_real2(geo, Pmat, idx, max_exact=10000, n_pool=2400, seed=17):
    sgr = [geo["bases"][b] for b in idx]
    used = sorted({r for s in sgr for r in s})
    g2l = {r: i for i, r in enumerate(used)}
    nr = len(used)
    sridx = [[g2l[r] for r in s] for s in sgr]
    lines_i, l_inc = VR.build_local_gens(geo["rays"], used)
    rvecs = [E.normalize(np.array(geo["rays"][r], dtype=complex)) for r in used]
    lvecs = [E.normalize(np.array(lv, dtype=complex)) for lv in lines_i]

    # Exact minimal rayset enumeration if small, else popcount-biased diverse sample
    tot_prod = 3 ** len(idx)
    rsets = set()
    if tot_prod <= max_exact:
        rsets_arr = [0]
        for s in sridx:
            nxt = set()
            for m in rsets_arr:
                for r in s:
                    nxt.add(m | (1 << r))
            rsets_arr = list(nxt)
        # Filter minimal raysets
        rsets_arr.sort(key=lambda x: x.bit_count())
        mins = []
        for m in rsets_arr:
            if not any((p & ~m) == 0 for p in mins):
                mins.append(m)
        rset_list = mins
    else:
        # 1. Exact minimal raysets of highest-incidence 9-basis subconfig (e.g. REAL9 or 8-of-9 + basis 0)
        #    extended across remaining m-9 bases — captures BOTH size-3..5 off-diag cuts AND size-7..9
        #    diagonal-pinning cuts (just like round4/build_real_certs.py)!
        m_len = len(sridx)
        deg = Counter(r for s in sridx for r in s)
        b_ord = sorted(range(m_len), key=lambda bi: -sum(deg[r] for r in sridx[bi]))
        core_bs = b_ord[:min(9, m_len)]
        ext_bs = b_ord[len(core_bs):]
        sub_rs = set()
        if len(core_bs) == 9:
            c_sridx = [sridx[bi] for bi in core_bs]
            ms9, _ = E.compute_minimal_rayset_masks(c_sridx, max_total=12000)
            if ms9:
                MC9 = E.MinConfig(rvecs, c_sridx, rset_masks=ms9, is_complete=True, precomp_gens=([], []))
                w9 = E.map_W_supports(MC9, check_imag=False)
                act9 = {ms9[wi] for wi in w9.get("active", ())} | {rm for rm in ms9 if rm.bit_count() <= 5}
                if len(act9) < 30:
                    act9 |= set(ms9[:min(80, len(ms9))])
                for rm in sorted(act9)[:120]:
                    cur = [rm]
                    for ebi in ext_bs:
                        nxt = []
                        for cm in cur:
                            if any((cm >> r) & 1 for r in sridx[ebi]):
                                nxt.append(cm)
                            else:
                                for r in sridx[ebi]:
                                    nxt.append(cm | (1 << r))
                        cur = nxt
                    for cm in cur:
                        sub_rs.add(cm)

        # 2. Plus exact branch-and-bound enumeration of smallest-rayset words (bit_count <= 5)
        small_rs = set(sub_rs)
        def enum_small(bi, cur_m, max_k):
            if cur_m.bit_count() > max_k:
                return
            if bi == m_len:
                small_rs.add(cur_m); return
            if len(small_rs) >= n_pool:
                return
            s = sridx[bi]
            for r in s:
                if (cur_m >> r) & 1:
                    enum_small(bi + 1, cur_m, max_k)
                    return
            for r in s:
                enum_small(bi + 1, cur_m | (1 << r), max_k)
        for mk_lim in (3, 4, 5, 6):
            if len(small_rs) < n_pool // 2:
                enum_small(0, 0, mk_lim)

        # 3. Plus high-degree & uniform random words for diversity
        rng = np.random.default_rng(seed)
        rset_set = set(small_rs)
        for it in range(n_pool * 3):
            if len(rset_set) >= n_pool + 500:
                break
            rm = 0
            for s in sridx:
                hit = [r for r in s if (rm >> r) & 1]
                if it < n_pool and hit and rng.random() < 0.85:
                    rm |= 1 << hit[0]
                elif it < n_pool:
                    w = np.array([deg[r] ** 1.6 for r in s], dtype=float)
                    w /= w.sum()
                    rm |= 1 << int(rng.choice(s, p=w))
                else:
                    rm |= 1 << s[int(rng.integers(3))]
            rset_set.add(rm)
        # Filter to STRICTLY minimal raysets so MC.rep_word(wi) is guaranteed 100% injective (no dup words!)
        # Keep active core extensions first, then smallest popcount!
        ordered_rs = sorted(rset_set, key=lambda x: (0 if x in sub_rs else 1, x.bit_count(), x))
        # Deduplicate supersets accurately by sorting by bit_count first while tagging priority
        by_sz = sorted(rset_set, key=lambda x: (x.bit_count(), 0 if x in sub_rs else 1, x))
        mins = []
        for m in by_sz:
            if not any((p & ~m) == 0 for p in mins):
                mins.append(m)
        # Keep all sub_rs minimal masks first, then fill up to n_pool with smallest
        prio_m = [m for m in mins if m in sub_rs]
        rest_m = [m for m in mins if m not in sub_rs]
        rset_list = (prio_m + rest_m)[:n_pool]

    MC = E.MinConfig(rvecs, sridx, rset_masks=rset_list, is_complete=(tot_prod <= max_exact),
                     precomp_gens=(lvecs, l_inc))
    MC._l2g = used
    return MC, sgr, used, lines_i, l_inc


def certify_real2_orbit(geo, Pmat, idx, K, w_budget=5.0, total_budget=30.0, node_cap=8000,
                        max_gd=2, n_pool=2400, seed=17):
    t0 = time.time()
    dl = t0 + total_budget
    MC, sgr, used, lines_i, l_inc = sample_mc_real2(geo, Pmat, idx, max_exact=10000, n_pool=n_pool, seed=seed)
    nl = len(lines_i); nr = len(used)
    planes = geo["planes"]
    loc_pl = [planes[r] for r in used]
    Lvec6 = [rvec6(np.outer(lv.real, lv.real)) for lv in MC.lines]
    Pmat_loc = [Pmat[r] for r in used]
    eligs = [MC.elig_word(i) for i in range(MC.nw)]

    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10

    # Dual-pruned 12-dir + random W(MC) solver over R^6
    rng = np.random.default_rng(seed + 101)
    basis_D = [
        np.diag([1.0, -1.0, 0.0]), np.diag([1.0, 0.0, -1.0]), np.diag([0.0, 1.0, -1.0]),
        np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], float),
        np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0]], float),
        np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0]], float),
    ]
    dvs_base = []
    for D in basis_D:
        dvs_base.append(-(DW6 * rvec6(D)))
        dvs_base.append(+(DW6 * rvec6(D)))

    nw = MC.nw
    by_pc = {}
    for i in range(nw):
        by_pc.setdefault(MC.rset_masks[i].bit_count(), []).append(i)
    ord_s = []
    for pc in sorted(by_pc):
        g = by_pc[pc]; rng.shuffle(g); ord_s.extend(g)
    active = list(ord_s[:min(24, nw)]); aset = set(active)
    last_binding = list(active)
    w_dl = t0 + w_budget
    scan_off = 0
    for rnd in range(22):
        if time.time() > w_dl:
            break
        wgr = [[used[r] for r in range(nr) if (MC.rset_masks[wi] >> r) & 1] for wi in active]
        P, A, bvec, cones, wrow0, nvar = build_W_socp6(Pmat, wgr)
        na = len(active); dmax = np.zeros(na)
        add_w = []; add_s = set()
        dvs = list(dvs_base)
        if rnd >= 2:
            for _ in range(4):
                R = rmat6(rng.normal(size=6)); R -= np.trace(R)/3.0 * np.eye(3)
                dvs.append(-(DW6 * rvec6(R / max(1e-9, np.linalg.norm(R, "fro")))))
        cap = nw if nw <= 600 else (200 if rnd < 3 else (500 if rnd < 7 else nw))
        done_b = 0
        for di, dv in enumerate(dvs):
            if time.time() > w_dl:
                break
            q = np.zeros(nvar); q[:6] = dv
            sol = clarabel.DefaultSolver(P, q, A, bvec, cones, st).solve()
            ss = str(sol.status).split(".")[-1]
            if ss in INFEAS:
                # Exact empty_W dual rounding!
                zw = np.array(sol.z[wrow0:wrow0 + 6 * na]).reshape(na, 6)
                Hws = [zw[qi] / DW6 for qi in range(na)]
                tot = sum(Hws, np.zeros(6))
                if np.linalg.eigvalsh(rmat6(tot))[0] > np.linalg.eigvalsh(rmat6(-tot))[0]:
                    Hws = [-h for h in Hws]
                hn = max((float(np.linalg.norm(h)) for h in Hws), default=1e-30)
                Hwn = [h / hn for h in Hws]
                for thr in (1e-2, 1e-4, 1e-8):
                    aq = [qi for qi in range(na) if float(np.linalg.norm(Hwn[qi])) > thr]
                    for S in (1 << 8, 1 << 12, 1 << 16, 1 << 20, 1 << 26, 1 << 32):
                        M = [0]*6; cuts_e = []; ok = True
                        for qi in aq:
                            hi = round_z6_bump(Hwn[qi], S, [planes[ri] for ri in wgr[qi]])
                            if hi is None:
                                ok = False; break
                            if is_psd_float6(hi):
                                continue
                            cuts_e.append([list(MC.rep_word(active[qi])), hi])
                            for t in range(6): M[t] -= hi[t]
                        if ok and cuts_e and VR.is_pd_sylvester(M):
                            return {"type": "empty_W", "cuts": cuts_e}, {
                                "tier": "empty_W", "n_cuts": len(cuts_e), "sec": round(time.time()-t0, 3)
                            }
                break
            if ss not in SOLVED:
                continue
            done_b += 1
            z = np.array(sol.z[wrow0:wrow0 + 6 * na]).reshape(na, 6)
            dmax = np.maximum(dmax, np.linalg.norm(z, axis=1))
            G = rmat6(sol.x[:6])
            cone = E.FastCone(MC, G=G.astype(complex), tol=1e-9)
            got = 0
            for off in range(min(nw, cap)):
                wi = ord_s[(scan_off + off) % nw]
                if wi not in aset and wi not in add_s and not cone.in_K(MC.rset_masks[wi]):
                    add_w.append(wi); add_s.add(wi); got += 1
                    if got >= 2:
                        scan_off = (scan_off + off + 1) % nw; break
            else:
                scan_off = (scan_off + min(nw, cap)) % nw
        if done_b >= len(dvs_base):
            kept = [active[qi] for qi in range(na) if dmax[qi] > 2e-4]
            if kept:
                last_binding = list(kept)
            if not add_w and cap >= nw:
                active = kept if kept else active; break
            active = list(dict.fromkeys(kept + add_w))[:110]
            aset = set(active)
        else:
            active = list(dict.fromkeys(last_binding + add_w))[:110]
            break

    # Harvest Z^6 single-word cuts on converged binding set
    harv = list(dict.fromkeys(last_binding + active))[:100]
    wgr_h = [[used[r] for r in range(nr) if (MC.rset_masks[wi] >> r) & 1] for wi in harv]
    Ph, Ah, bh, ch, wrow_h, nvh = build_W_socp6(Pmat, wgr_h)
    hdirs = list(dvs_base)
    for _ in range(16):
        R = rmat6(rng.normal(size=6)); R -= np.trace(R)/3.0 * np.eye(3)
        hdirs.append(-(DW6 * rvec6(R / max(1e-9, np.linalg.norm(R, "fro")))))
    word_cuts = []; wc_seen = {}
    def add_wc(w, hi):
        hi = gcd_red(hi)
        tk = tuple(hi)
        if tk in wc_seen:
            return wc_seen[tk]
        cid = len(word_cuts); wc_seen[tk] = cid
        word_cuts.append([list(w), list(hi)])
        return cid

    for dv in hdirs:
        q = np.zeros(nvh); q[:6] = dv
        sol = clarabel.DefaultSolver(Ph, q, Ah, bh, ch, st).solve()
        if str(sol.status).split(".")[-1] not in SOLVED:
            continue
        z = np.array(sol.z[wrow_h:wrow_h + 6 * len(harv)]).reshape(len(harv), 6)
        for qi, wi in enumerate(harv):
            if float(np.linalg.norm(z[qi])) < 3e-3:
                continue
            hv = z[qi] / DW6
            hn = float(np.linalg.norm(hv))
            pls = [planes[ri] for ri in wgr_h[qi]]
            for sgn in (1.0, -1.0):
                hi = round_z6_bump(sgn * hv / hn, 1 << 12, pls)
                if hi is not None and not is_psd_float6(hi):
                    add_wc(MC.rep_word(wi), hi)
                    break

    if len(word_cuts) >= 4:
        pe = combine_cuts_pd6([c[1] for c in word_cuts])
        if pe is not None:
            return {"type": "empty_W",
                    "cuts": [[word_cuts[j][0], [cj * x for x in word_cuts[j][1]]] for j, cj in pe]}, {
                "tier": "empty_W", "n_cuts": len(pe), "sec": round(time.time()-t0, 3)
            }

    # Prune LP-binding solver cuts (<= 90)
    solver_cids = list(range(len(word_cuts)))
    if len(solver_cids) > 90:
        raw_c = np.array([DW6 * np.array(c[1], float) for c in word_cuts])
        cf_c = raw_c / np.maximum(np.linalg.norm(raw_c, axis=1, keepdims=True), 1.0)
        sc_cnt = Counter()
        for dv in hdirs:
            r = opt.linprog(dv, A_ub=-cf_c, b_ub=np.zeros(len(word_cuts)),
                            A_eq=[[1,1,1,0,0,0]], b_eq=[1.0], bounds=(-1,1), method="highs")
            if r.success and r.ineqlin is not None and r.ineqlin.marginals is not None:
                for ci in np.nonzero(np.abs(r.ineqlin.marginals) > 1e-9)[0]:
                    sc_cnt[int(ci)] += 1
        solver_cids = [ci for ci, _ in sc_cnt.most_common(90)] or solver_cids[:90]

    w_act = list(last_binding[:48])
    w_act_set = set(w_act)
    ml_cache = {}
    def mlists(mk):
        v = ml_cache.get(mk)
        if v is not None: return v
        ls, ps = [], []
        x = mk & ((1 << nl) - 1)
        while x:
            lb = x & -x; ls.append(lb.bit_length()-1); x ^= lb
        x = mk >> nl
        while x:
            lb = x & -x; ps.append(lb.bit_length()-1); x ^= lb
        ml_cache[mk] = (ls, ps)
        return ls, ps

    def expand_mk(hi, mk):
        out = mk
        for li in range(nl):
            if not ((out >> li) & 1) and VR.quad(lines_i[li], hi) >= 0:
                out |= 1 << li
        for pi in range(nr):
            b = nl + pi
            if not ((out >> b) & 1) and VR.psd_plane(loc_pl[pi], hi):
                out |= 1 << b
        return out

    raw_prunes = []; p_dedup = {}
    def reg_prune(masks, Hs, cp):
        key = (tuple(masks), tuple(tuple(h) for h in Hs), tuple(sorted(cp)))
        if key in p_dedup: return p_dedup[key]
        pid = len(raw_prunes); raw_prunes.append((list(masks), [list(h) for h in Hs], sorted(cp)))
        p_dedup[key] = pid; return pid

    def solve_lin(bins, g_stack, need_cert=False, use_all=False, expand=True):
        key = tuple(sorted(bins))
        for m in key:
            if m == 0:
                if need_cert:
                    return False, None, ["P", reg_prune([0], [[-1,-1,-1,0,0,0]], [])], [0]
                return False, None, None, None
        cids = list(range(len(word_cuts))) if use_all else solver_cids
        his = [word_cuts[i][1] for i in cids] + [list(g) for g in g_stack]
        nw_c = len(cids); nc = len(his)
        k = len(key); bls, bps = [], []; tl = tp = 0
        for mk in key:
            ls, ps = mlists(mk); bls.append(ls); bps.append(ps); tl += len(ls); tp += len(ps)
        d, sd = 6, 3
        nvar = d + tl + sd * tp
        rows, cols, vals, b = [], [], [], []
        for i in range(3): rows.append(0); cols.append(i); vals.append(1.0)
        b.append(1.0); r = 1; brow0 = r
        lo = d; po = d + tl
        for bi in range(k):
            for li in bls[bi]:
                lv = Lvec6[li]
                for i in range(d):
                    if lv[i] != 0.0: rows.append(r+i); cols.append(lo); vals.append(float(lv[i]))
                lo += 1
            for pi in bps[bi]:
                Pm = Pmat_loc[pi]; ni, nj = np.nonzero(Pm)
                for ii, jj in zip(ni, nj): rows.append(r+int(ii)); cols.append(po+int(jj)); vals.append(float(Pm[ii, jj]))
                po += sd
            for i in range(d): rows.append(r+i); cols.append(i); vals.append(-1.0); b.append(0.0)
            r += d
        cones = [clarabel.ZeroConeT(r)]; crow0 = r
        if nc > 0:
            raw = np.array([DW6 * np.array(h, float) for h in his])
            esc = np.maximum(np.linalg.norm(raw, axis=1), 1.0)
            cf = raw / esc[:, None]
            for j in range(nc):
                for i in range(d):
                    if cf[j, i] != 0.0: rows.append(r+j); cols.append(i); vals.append(-float(cf[j, i]))
                b.append(0.0)
            r += nc; cones.append(clarabel.NonnegativeConeT(nc))
        else:
            esc = np.ones(0)
        if tl > 0:
            for li in range(tl): rows.append(r+li); cols.append(d+li); vals.append(-1.0); b.append(0.0)
            r += tl; cones.append(clarabel.NonnegativeConeT(tl))
        po = d + tl
        for _ in range(tp):
            for jj in range(sd): rows.append(r+jj); cols.append(po+jj); vals.append(-1.0); b.append(0.0)
            po += sd; r += sd; cones.append(clarabel.SecondOrderConeT(sd))
        sol = clarabel.DefaultSolver(
            sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
            sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
            np.array(b), cones, st
        ).solve()
        ss = str(sol.status).split(".")[-1]
        if ss in SOLVED:
            return True, rmat6(sol.x[:6]), None, None
        if ss not in INFEAS:
            return True, None, None, None
        if not need_cert:
            return False, None, None, None
        zb = np.array(sol.z[brow0:brow0+d*k]).reshape(k, d)
        zc = (np.maximum(0.0, np.array(sol.z[crow0:crow0+nc])) / esc) if nc > 0 else np.zeros(0)
        Hbs = [zb[bi] / DW6 for bi in range(k)]
        csum = sum((zc[j] * np.array(his[j], float) for j in range(nc) if zc[j] > 0), np.zeros(6))
        tot = sum(Hbs, np.zeros(6)) + csum
        if np.linalg.eigvalsh(rmat6(tot))[0] > np.linalg.eigvalsh(rmat6(-tot))[0]:
            Hbs = [-h for h in Hbs]
            zc = (np.maximum(0.0, -np.array(sol.z[crow0:crow0+nc])) / esc) if nc > 0 else np.zeros(0)
        hn = max(
            max((float(np.linalg.norm(h)) for h in Hbs), default=0.0),
            max((float(zc[j] * max(1.0, np.linalg.norm(np.array(his[j], float)))) for j in range(nc)), default=0.0),
            1e-30,
        )
        Hbn = [h / hn for h in Hbs]; zcn = zc / hn
        act_b = [bi for bi in range(k) if float(np.linalg.norm(Hbn[bi])) > 1e-7]
        for S in (1<<8, 1<<11, 1<<14, 1<<18, 1<<22, 1<<28, 1<<34):
            M = [0]*6; ok = True; cp = []; gp = []
            for j in range(nc):
                cj = int(round(S * float(zcn[j])))
                if cj > 0:
                    hh = his[j]
                    for t in range(6): M[t] -= cj * hh[t]
                    if j < nw_c: cp.append((cids[j], cj))
                    else: gp.append([j - nw_c, cj])
            Hbi = []; Hbk = []
            for bi in act_b:
                hi = round_z6_bump(Hbn[bi], S, [loc_pl[p] for p in bps[bi]], [lines_i[l] for l in bls[bi]])
                if hi is None: ok = False; break
                if is_psd_float6(hi): continue
                Hbi.append(hi); Hbk.append(key[bi])
                for t in range(6): M[t] -= hi[t]
            if ok and VR.is_pd_sylvester(M):
                gg = 0
                for hi in Hbi:
                    for x in hi: gg = math.gcd(gg, abs(x))
                for _, v in cp: gg = math.gcd(gg, v)
                for _, v in gp: gg = math.gcd(gg, v)
                if gg > 1:
                    Hbi = [[x//gg for x in hi] for hi in Hbi]
                    cp = [(ci, v//gg) for ci, v in cp]
                    gp = [[gi, v//gg] for gi, v in gp]
                om = [expand_mk(Hbi[i], Hbk[i]) for i in range(len(Hbi))] if expand else Hbk
                pid = reg_prune(om, Hbi, cp)
                return False, None, (["P", pid, sorted(gp)] if gp else ["P", pid]), om
        return False, None, None, None

    def solve_curved(bins, g_stack, need_cert=False, scan_n=24, max_rounds=3):
        key = tuple(sorted(bins)); k = len(key)
        bls, bps = [], []; tl = tp = 0
        for mk in key:
            ls, ps = mlists(mk); bls.append(ls); bps.append(ps); tl += len(ls); tp += len(ps)
        d, sd = 6, 3; ng = len(g_stack)
        if ng > 0:
            graw = np.array([DW6 * np.array(g, float) for g in g_stack])
            gsc = np.maximum(np.linalg.norm(graw, axis=1), 1.0)
            gcf = graw / gsc[:, None]
        else:
            gsc = np.ones(0); gcf = np.zeros((0, 6))
        spos = [0]
        last_G = None
        for _ in range(max_rounds):
            if time.time() > dl + (6.0 if need_cert else 0.0):
                return None, last_G, None, None
            wa = list(w_act); nwa = len(wa)
            wg = [[used[r] for r in range(nr) if (MC.rset_masks[wi] >> r) & 1] for wi in wa]
            twp = sum(len(g) for g in wg)
            nvar = d + tl + sd * (tp + twp)
            rows, cols, vals, b = [], [], [], []
            for i in range(3): rows.append(0); cols.append(i); vals.append(1.0)
            b.append(1.0); r = 1; brow0 = r
            lo = d; po = d + tl
            for bi in range(k):
                for li in bls[bi]:
                    lv = Lvec6[li]
                    for i in range(d):
                        if lv[i] != 0.0: rows.append(r+i); cols.append(lo); vals.append(float(lv[i]))
                    lo += 1
                for pi in bps[bi]:
                    Pm = Pmat_loc[pi]; ni, nj = np.nonzero(Pm)
                    for ii, jj in zip(ni, nj): rows.append(r+int(ii)); cols.append(po+int(jj)); vals.append(float(Pm[ii, jj]))
                    po += sd
                for i in range(d): rows.append(r+i); cols.append(i); vals.append(-1.0); b.append(0.0)
                r += d
            wrow0 = r
            for gs in wg:
                for gri in gs:
                    Pm = Pmat[gri]; ni, nj = np.nonzero(Pm)
                    for ii, jj in zip(ni, nj): rows.append(r+int(ii)); cols.append(po+int(jj)); vals.append(float(Pm[ii, jj]))
                    po += sd
                for i in range(d): rows.append(r+i); cols.append(i); vals.append(-1.0); b.append(0.0)
                r += d
            cones = [clarabel.ZeroConeT(r)]; grow0 = r
            if ng > 0:
                for j in range(ng):
                    for i in range(d):
                        if gcf[j, i] != 0.0: rows.append(r+j); cols.append(i); vals.append(-float(gcf[j, i]))
                    b.append(0.0)
                r += ng; cones.append(clarabel.NonnegativeConeT(ng))
            if tl > 0:
                for li in range(tl): rows.append(r+li); cols.append(d+li); vals.append(-1.0); b.append(0.0)
                r += tl; cones.append(clarabel.NonnegativeConeT(tl))
            po = d + tl
            for _ in range(tp + twp):
                for jj in range(sd): rows.append(r+jj); cols.append(po+jj); vals.append(-1.0); b.append(0.0)
                po += sd; r += sd; cones.append(clarabel.SecondOrderConeT(sd))
            sol = clarabel.DefaultSolver(
                sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
                sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
                np.array(b), cones, st
            ).solve()
            ss = str(sol.status).split(".")[-1]
            if ss in SOLVED:
                G = rmat6(sol.x[:6]); last_G = G
                if scan_n == 0 or len(w_act) >= 130:
                    return True, G, None, None
                cn = E.FastCone(MC, G=G.astype(complex), tol=1e-9)
                add = 0
                for off in range(min(nw, scan_n)):
                    wi = ord_s[(spos[0] + off) % nw]
                    if wi not in w_act_set and not cn.in_K(MC.rset_masks[wi]):
                        w_act.append(wi); w_act_set.add(wi); add += 1
                        if add >= 4 or len(w_act) >= 130: break
                spos[0] = (spos[0] + min(nw, scan_n)) % nw
                if add == 0:
                    return True, G, None, None
                continue
            if ss not in INFEAS:
                return None, last_G, None, None
            if not need_cert:
                return False, None, None, None
            zb = np.array(sol.z[brow0:brow0+d*k]).reshape(k, d)
            zw = np.array(sol.z[wrow0:wrow0+d*nwa]).reshape(nwa, d) if nwa else np.zeros((0, d))
            zg = (np.maximum(0.0, np.array(sol.z[grow0:grow0+ng])) / gsc) if ng else np.zeros(0)
            Hbs = [zb[bi]/DW6 for bi in range(k)]; Hws = [zw[qi]/DW6 for qi in range(nwa)]
            gsum = sum((zg[j]*np.array(g_stack[j], float) for j in range(ng) if zg[j] > 0), np.zeros(6))
            tot = sum(Hbs, np.zeros(6)) + sum(Hws, np.zeros(6)) + gsum
            if np.linalg.eigvalsh(rmat6(tot))[0] > np.linalg.eigvalsh(rmat6(-tot))[0]:
                Hbs = [-h for h in Hbs]; Hws = [-h for h in Hws]
                zg = (np.maximum(0.0, -np.array(sol.z[grow0:grow0+ng])) / gsc) if ng else np.zeros(0)
            hn = max(
                max((float(np.linalg.norm(h)) for h in Hbs), default=0.0),
                max((float(np.linalg.norm(h)) for h in Hws), default=0.0),
                max((float(zg[j]*max(1.0, np.linalg.norm(np.array(g_stack[j], float)))) for j in range(ng)), default=0.0),
                1e-30,
            )
            Hbn = [h/hn for h in Hbs]; Hwn = [h/hn for h in Hws]; zgn = zg/hn
            ab = [bi for bi in range(k) if float(np.linalg.norm(Hbn[bi])) > 1e-7]
            wn = [float(np.linalg.norm(Hwn[qi])) for qi in range(nwa)]
            for thr in (2e-2, 4e-3, 4e-4, 1e-8):
                aq = sorted((qi for qi in range(nwa) if wn[qi] > thr), key=lambda q: -wn[q])
                for S in (1<<8, 1<<10, 1<<13, 1<<17, 1<<22, 1<<28, 1<<34):
                    if thr > 1e-7 and S > (1<<18): break
                    M = [0]*6; ok = True; gp = []
                    for j in range(ng):
                        cj = int(round(S*float(zgn[j])))
                        if cj > 0:
                            gp.append([j, cj])
                            for t in range(6): M[t] -= cj * g_stack[j][t]
                    Hbi = []; Hbk = []
                    for bi in ab:
                        hi = round_z6_bump(Hbn[bi], S, [loc_pl[p] for p in bps[bi]], [lines_i[l] for l in bls[bi]])
                        if hi is None: ok = False; break
                        if is_psd_float6(hi): continue
                        Hbi.append(hi); Hbk.append(key[bi])
                        for t in range(6): M[t] -= hi[t]
                    if not ok: continue
                    Hwi = []
                    for qi in aq:
                        hi = round_z6_bump(Hwn[qi], S, [planes[ri] for ri in wg[qi]])
                        if hi is None: ok = False; break
                        if is_psd_float6(hi): continue
                        Hwi.append((wa[qi], hi))
                        for t in range(6): M[t] -= hi[t]
                    if ok and VR.is_pd_sylvester(M):
                        cpm = {}
                        for wi_q, hi_q in Hwi:
                            g0 = 0
                            for x in hi_q: g0 = math.gcd(g0, abs(x))
                            hq = [x//g0 for x in hi_q] if g0 > 1 else hi_q
                            cid = add_wc(MC.rep_word(wi_q), hq)
                            if len(solver_cids) < 110 and cid not in solver_cids:
                                solver_cids.append(cid)
                            cpm[cid] = cpm.get(cid, 0) + (g0 if g0 > 1 else 1)
                        gg = 0
                        for hi in Hbi:
                            for x in hi: gg = math.gcd(gg, abs(x))
                        for v in cpm.values(): gg = math.gcd(gg, v)
                        for _, v in gp: gg = math.gcd(gg, v)
                        if gg > 1:
                            Hbi = [[x//gg for x in hi] for hi in Hbi]
                            cpm = {kk: vv//gg for kk, vv in cpm.items()}
                            gp = [[gi, v//gg] for gi, v in gp]
                        om = [expand_mk(Hbi[i], Hbk[i]) for i in range(len(Hbi))]
                        pid = reg_prune(om, Hbi, sorted(cpm.items()))
                        return False, None, (["P", pid, sorted(gp)] if gp else ["P", pid]), om
            return None, last_G, None, None
        return None, last_G, None, None

    # Find Chebyshev-like feasible center G_c via tiny LP/SDP
    def box_center(g_stack):
        his = [word_cuts[i][1] for i in solver_cids] + [list(g) for g in g_stack]
        nc = len(his); nvar = 7
        rows, cols, vals, b = [], [], [], []
        for i in range(3): rows.append(0); cols.append(i); vals.append(1.0)
        b.append(1.0); r = 1
        cones = [clarabel.ZeroConeT(1)]
        if nc > 0:
            raw = np.array([DW6 * np.array(h, float) for h in his])
            cf = raw / np.maximum(np.linalg.norm(raw, axis=1, keepdims=True), 1.0)
            for j in range(nc):
                for k in range(6):
                    if cf[j, k] != 0.0: rows.append(r+j); cols.append(k); vals.append(-float(cf[j, k]))
                rows.append(r+j); cols.append(6); vals.append(1.0); b.append(0.0)
            r += nc; cones.append(clarabel.NonnegativeConeT(nc))
        Itri = _R6_TO_TRI3[0] + _R6_TO_TRI3[1] + _R6_TO_TRI3[2]
        for ti in range(6):
            for k in range(6):
                if _R6_TO_TRI3[k, ti] != 0.0: rows.append(r+ti); cols.append(k); vals.append(-float(_R6_TO_TRI3[k, ti]))
            if Itri[ti] != 0.0: rows.append(r+ti); cols.append(6); vals.append(float(Itri[ti]))
            b.append(0.0)
        r += 6; cones.append(clarabel.PSDTriangleConeT(3))
        q = np.zeros(7); q[6] = -1.0
        sol = clarabel.DefaultSolver(
            sp.csc_matrix((7, 7)), q,
            sp.csc_matrix((vals, (rows, cols)), shape=(r, 7)),
            np.array(b), cones, st
        ).solve()
        ss = str(sol.status).split(".")[-1]
        if ss in SOLVED:
            return float(sol.x[6]), rmat6(sol.x[:6])
        return -1.0, None

    def bisect_L6(Gn, Gp):
        vn = rvec6(Gn); vp = rvec6(Gp); d = vp - vn
        nrm = float(np.linalg.norm(d))
        if nrm < 1e-10: return None
        du = d / nrm; vm = 0.5*(vn + vp)
        for S in (24, 64, 256, 1024, 8192, 65536):
            L = [int(round(S*float(du[k]))) for k in range(6)]
            if not any(L): continue
            c0 = -int(round(float(np.dot(DW6*np.array(L, float), vm))))
            L[0] += c0; L[1] += c0; L[2] += c0
            if not any(L): continue
            hf = DW6 * np.array(L, float)
            if float(np.dot(hf, vp)) > 1e-9 and float(np.dot(hf, vn)) < -1e-9:
                return gcd_red(L)
        return None

    tie = rng.random(nw)
    hard_ord = sorted(range(nw), key=lambda i: (eligs[i].bit_count(), MC.rset_masks[i].bit_count(), float(tie[i])))
    word_list = []; wi2id = {}
    def gwid(wi):
        if wi not in wi2id: wi2id[wi] = len(word_list); word_list.append(wi)
        return wi2id[wi]

    def uses_gd(nd, d):
        stk = [nd]
        while stk:
            x = stk.pop()
            if x[0] == "P":
                if len(x) == 3 and any(gi == d for gi, _ in x[2]): return True
            elif x[0] == "G": stk.append(x[2]); stk.append(x[3])
            elif x[0] == "F": stk.append(x[3])
            elif x[0] == "B": stk.extend(x[2])
        return False

    def shift_gd(nd, d):
        tg = nd[0]
        if tg == "P":
            return nd if len(nd) == 2 else ["P", nd[1], [[gi-1 if gi>d else gi, gc] for gi, gc in nd[2]]]
        if tg == "G": return ["G", nd[1], shift_gd(nd[2], d), shift_gd(nd[3], d)]
        if tg == "F": return ["F", nd[1], nd[2], shift_gd(nd[3], d)]
        return ["B", nd[1], [shift_gd(ch, d) for ch in nd[2]]]

    def solve_box(g_stack, depth):
        if time.time() > dl: return None
        tv, Gc = box_center(g_stack)
        if Gc is None or tv < -1e-7:
            his = [c[1] for c in word_cuts] + [list(g) for g in g_stack]
            pe = combine_cuts_pd6(his)
            if pe is not None:
                nwc = len(word_cuts)
                cp = [(j, cj) for j, cj in pe if j < nwc]
                gp = [[j - nwc, cj] for j, cj in pe if j >= nwc]
                pid = reg_prune([], [], cp)
                return ["P", pid, sorted(gp)] if gp else ["P", pid]
            return None
        ev = float(np.linalg.eigvalsh(Gc)[0])
        if ev < 0: Gc = Gc + (-ev + 1e-8)*np.eye(3); Gc /= np.trace(Gc)

        # Prefer seeding at I/3 if in box & passes w_act
        i3 = np.eye(3)/3.0
        cn_gc = E.FastCone(MC, G=(Gc*3.0).astype(complex))
        hp = hard_ord[:60]
        cl = E.find_clique(MC, cn_gc, hp[:46], K+1, budget=1500)
        if len(cl) == K+1:
            # Try instant clique!
            pp = {}; okc = True
            for i in range(K+1):
                for j in range(i+1, K+1):
                    mk = eligs[cl[i]] & eligs[cl[j]]
                    f, _, pnd, _ = solve_lin((mk,), g_stack, need_cert=True, expand=(depth>0))
                    if f or pnd is None:
                        jf, _, jp, _ = solve_curved((mk,), g_stack, need_cert=True, scan_n=24)
                        if jf is False and jp is not None: pnd = jp
                        else: okc = False; break
                    pp[(i, j)] = pnd
                if not okc: break
            if okc:
                wids = [gwid(w) for w in cl]
                def mk_cl(i):
                    subs = [pp[(r, i)] for r in range(i)]
                    if i < K: subs.append(mk_cl(i+1))
                    return ["B", wids[i], subs]
                return mk_cl(0)

        ok_r, Sr, _ = RK.refute_kpart(MC, cn_gc, K=K, seed_wis=list(cl)+hp[:K+3],
                                      max_steps=38, node_cap=12000, time_cap=1.2)
        S = list(dict.fromkeys(Sr if (ok_r and Sr) else (list(cl)+hp[:K+4])))[:28]
        if depth == 0:
            his_all = [c[1] for c in word_cuts]
            if all(float(np.dot(DW6*np.array(h, float), rvec6(i3))) >= -1e-7 for h in his_all):
                ci3 = E.FastCone(MC, G=np.eye(3, dtype=complex))
                if all(ci3.in_K(MC.rset_masks[wi]) for wi in w_act[:40]):
                    oki, Si, _ = RK.refute_kpart(MC, ci3, K=K, seed_wis=S[:K+4],
                                                 max_steps=32, node_cap=8000, time_cap=0.8)
                    if oki and Si:
                        S = list(dict.fromkeys(list(Si) + S))[:28]; Gc = i3
        Sset = set(S)
        lcache = {}; ccache = {}; sub_p = []
        ldead = dl if depth >= max_gd else min(dl, time.time() + max(4.0, (dl - time.time()) * 0.58))
        swit = None
        for step in range(36):
            if time.time() > ldead: break
            cnt = [0]; cin = [0]
            def dfs(rem, bins):
                if cnt[0] >= node_cap or time.time() > ldead: return ("AB", None, None)
                if bins:
                    nb = len(bins)
                    for r in range(nb):
                        kk = (bins[r],)
                        if kk not in lcache:
                            f, g, _, _ = solve_lin(kk, g_stack, False)
                            lcache[kk] = (f, g)
                        if not lcache[kk][0]:
                            cnt[0] += 1; return ("P", kk, None)
                    if nb >= 2:
                        for i in range(nb):
                            for j in range(i+1, nb):
                                kk = tuple(sorted((bins[i], bins[j])))
                                if kk not in lcache:
                                    f, g, _, _ = solve_lin(kk, g_stack, False)
                                    lcache[kk] = (f, g)
                                if not lcache[kk][0]:
                                    cnt[0] += 1; return ("P", kk, None)
                    kk = tuple(sorted(bins))
                    if kk not in lcache:
                        f, g, _, _ = solve_lin(kk, g_stack, False)
                        lcache[kk] = (f, g)
                    f, G = lcache[kk]
                    if not f:
                        cnt[0] += 1; return ("P", kk, None)
                    if nb <= 2 and rem and cin[0] < 100:
                        if kk in ccache and ccache[kk] is False:
                            cnt[0] += 1; return ("PC", kk, None)
                        cin[0] += 1
                        jf, _, _, _ = solve_curved(kk, g_stack, False, scan_n=0, max_rounds=1)
                        if jf is False:
                            ccache[kk] = False; cnt[0] += 1; return ("PC", kk, None)
                    if not rem:
                        if kk in ccache and ccache[kk] is False:
                            cnt[0] += 1; return ("PC", kk, None)
                        jf, jG, _, _ = solve_curved(kk, g_stack, False, scan_n=24, max_rounds=3)
                        if jf is False:
                            ccache[kk] = False; cnt[0] += 1; return ("PC", kk, None)
                        return ("SAT", bins, jG if jG is not None else G)
                elif not rem:
                    return ("SAT", (), None)
                for wi in rem:
                    ew = eligs[wi]
                    for r, b in enumerate(bins):
                        if (b & ~ew) == 0:
                            cnt[0] += 1
                            rs = dfs([x for x in rem if x != wi], bins)
                            return rs if rs[0] in ("SAT", "AB") else ("F", wi, (r, rs))
                bwi = None; bsc = (999, 999999)
                for wi in rem[:28]:
                    ew = eligs[wi]; okc = 0; tb = 0
                    for b in bins:
                        it = b & ew
                        if it:
                            kk = (it,)
                            if kk not in lcache:
                                f, g, _, _ = solve_lin(kk, g_stack, False); lcache[kk] = (f, g)
                            if lcache[kk][0]: okc += 1; tb += it.bit_count()
                    if (okc, tb) < bsc:
                        bsc = (okc, tb); bwi = wi
                        if okc == 0: break
                nrem = [x for x in rem if x != bwi]; ew = eligs[bwi]; cnt[0] += 1; kids = []
                for r in range(len(bins)):
                    rs = dfs(nrem, bins[:r] + (bins[r]&ew,) + bins[r+1:])
                    if rs[0] in ("SAT", "AB"): return rs
                    kids.append(rs)
                if len(bins) < K:
                    rs = dfs(nrem, bins + (ew,))
                    if rs[0] in ("SAT", "AB"): return rs
                    kids.append(rs)
                return ("B", bwi, kids)

            res = dfs(list(S), ())
            if res[0] in ("P", "PC", "F", "B"):
                rcache = {}
                def rnd_nd(sk):
                    tg = sk[0]
                    if tg in ("P", "PC"):
                        kk = sk[1]
                        if kk in rcache: return rcache[kk]
                        for pms, pnd in sub_p:
                            if VR.match_subseteq(pms, kk):
                                rcache[kk] = pnd; return pnd
                        f, _, pnd, om = solve_lin(kk, g_stack, True, use_all=(tg=="PC" and len(word_cuts)<=300))
                        if not f and pnd is not None:
                            rcache[kk] = pnd
                            if om and len(sub_p) < 350: sub_p.append((om, pnd))
                            return pnd
                        jf, _, jp, om = solve_curved(kk, g_stack, True, scan_n=0, max_rounds=1)
                        if jf is False and jp is not None:
                            rcache[kk] = jp
                            if om and len(sub_p) < 350: sub_p.append((om, jp))
                            return jp
                        return None
                    if tg == "F":
                        rs = rnd_nd(sk[2][1])
                        return None if rs is None else ["F", gwid(sk[1]), sk[2][0], rs]
                    rk = []
                    for ch in sk[2]:
                        rc = rnd_nd(ch)
                        if rc is None: return None
                        rk.append(rc)
                    return ["B", gwid(sk[1]), rk]
                tn = rnd_nd(res)
                if tn is not None: return tn
                break
            if res[0] == "AB": break
            lbins, gw = res[1], res[2]
            if gw is not None:
                dist = float(np.linalg.norm(gw - Gc, "fro"))
                if swit is None or dist > float(np.linalg.norm(swit - Gc, "fro")):
                    swit = gw
                if len(w_act) < 130:
                    cnw = E.FastCone(MC, G=gw.astype(complex), tol=1e-9)
                    add = 0
                    for wi in ord_s[:min(nw, 240)]:
                        if wi not in w_act_set and not cnw.in_K(MC.rset_masks[wi]):
                            w_act.append(wi); w_act_set.add(wi); add += 1
                            if add >= 4: break
                    if add > 0: continue
            if len(S) >= 48: break
            cg = E.FastCone(MC, G=((gw if gw is not None else Gc)*3.0).astype(complex))
            cands = sorted((wi for wi in hard_ord[:min(nw, 1600)] if wi not in Sset),
                           key=lambda wi: (max((b & eligs[wi]).bit_count() for b in lbins),
                                           sum((b & eligs[wi]).bit_count() for b in lbins)))[:32]
            bwi = None; bsc = (999, 999999)
            for wi in cands:
                ew = eligs[wi]; okb = 0; tp2 = 0
                for b in lbins:
                    it = b & ew
                    if it and cg.feasible(it): okb += 1; tp2 += it.bit_count()
                if (okb, tp2) < bsc:
                    bsc = (okb, tp2); bwi = wi
                    if okb == 0: break
            if bwi is None: break
            S.insert(0, bwi); Sset.add(bwi)

        if depth >= max_gd or time.time() > dl or swit is None:
            return None
        L6 = bisect_L6(Gc, swit)
        if L6 is None: return None
        rn = solve_box(g_stack + ([-x for x in L6],), depth + 1)
        if rn is None: return None
        if not uses_gd(rn, depth): return shift_gd(rn, depth)
        ln = solve_box(g_stack + (L6,), depth + 1)
        if ln is None: return None
        if not uses_gd(ln, depth): return shift_gd(ln, depth)
        return ["G", L6, ln, rn]

    tn = solve_box((), 0)
    if tn is None:
        return None, {"tier": "unresolved", "sec": round(time.time()-t0, 3), "ncuts": len(word_cuts)}

    # Compact to strictly referenced words, cuts, prunes
    uw, up = set(), set(); n_nd = 0; n_g = 0
    stk = [tn]
    while stk:
        x = stk.pop(); n_nd += 1
        if x[0] == "P": up.add(x[1])
        elif x[0] == "G": n_g += 1; stk.append(x[2]); stk.append(x[3])
        elif x[0] == "F": uw.add(x[1]); stk.append(x[3])
        else: uw.add(x[1]); stk.extend(x[2])
    if not uw: uw.add(gwid(0))
    wo = sorted(uw); wm = {o: n for n, o in enumerate(wo)}
    out_w = [list(MC.rep_word(word_list[o])) for o in wo]
    uc = {ci for pid in up for ci, _ in raw_prunes[pid][2]}
    co = sorted(uc); cm = {o: n for n, o in enumerate(co)}
    out_c = [word_cuts[i] for i in co]
    po = sorted(up); pm = {o: n for n, o in enumerate(po)}
    out_p = [[raw_prunes[o][0], raw_prunes[o][1], [[cm[ci], cc] for ci, cc in raw_prunes[o][2]]] for o in po]
    def remap(x):
        if x[0] == "P": return ["P", pm[x[1]]] if len(x) == 2 else ["P", pm[x[1]], x[2]]
        if x[0] == "G": return ["G", x[1], remap(x[2]), remap(x[3])]
        if x[0] == "F": return ["F", wm[x[1]], x[2], remap(x[3])]
        return ["B", wm[x[1]], [remap(ch) for ch in x[2]]]
    cobj = {"type": "tree", "K": K, "words": out_w, "cuts": out_c, "prunes": out_p, "tree": remap(tn)}
    return cobj, {"tier": "tree", "nodes": n_nd, "nG": n_g, "n_cuts": len(out_c), "n_prunes": len(out_p),
                  "sec": round(time.time()-t0, 3)}


_GEO = None; _PMAT = None
def _init():
    global _GEO, _PMAT
    _GEO = VR.build_real2_geo()
    _PMAT = [E.block_matrix6(E.plane_basis_r(E.normalize(np.array(r, dtype=complex)))) for r in _GEO["rays"]]


def _work(args):
    tag, idx, m, K, sz, r4st, wb, tb, ncap, mgd, npool, soff = args
    cobj, info = certify_real2_orbit(_GEO, _PMAT, idx, K, w_budget=wb, total_budget=tb,
                                     node_cap=ncap, max_gd=mgd, n_pool=npool,
                                     seed=sum(idx)*31 + m*7 + soff)
    info.update({"tag": tag, "idx": idx, "m": m, "K": K, "orbit_size": sz, "r4_status": r4st})
    ent = ({"tag": tag, "idx": idx, "m": m, "K": K, "orbit_size": sz, "proof": cobj}
           if cobj is not None else None)
    return info, ent


def save_real2_shards(entries_dict, max_shard_bytes=8_800_000, level=9):
    cert_dir = os.path.join(R6, "certs")
    ordered = sorted(entries_dict.values(), key=lambda e: (e["m"], e["tag"], e["idx"]))
    if not ordered:
        return []
    raw_cap = int(max_shard_bytes * 3.4)
    shards = []; cur = []; csz = 0
    for e in ordered:
        es = len(json.dumps(e, separators=(",", ":")))
        if cur and csz + es > raw_cap:
            shards.append(cur); cur = [e]; csz = es
        else:
            cur.append(e); csz += es
    if cur: shards.append(cur)
    final = []
    for sh in shards:
        buf = gzip.compress(json.dumps({"kind": "real2_all_state_bundle_z6", "entries": sh},
                                       separators=(",", ":")).encode("utf-8"), compresslevel=level)
        if len(buf) <= max_shard_bytes or len(sh) == 1:
            final.append((sh, buf))
        else:
            mid = len(sh)//2
            for part in (sh[:mid], sh[mid:]):
                final.append((part, gzip.compress(
                    json.dumps({"kind": "real2_all_state_bundle_z6", "entries": part},
                               separators=(",", ":")).encode("utf-8"), compresslevel=level)))
    written = []
    for si, (sh, buf) in enumerate(final, 1):
        op = os.path.join(cert_dir, f"real2_r6_s{si:02d}.json.gz")
        tp = op + ".tmp"
        open(tp, "wb").write(buf); os.replace(tp, op)
        written.append((os.path.basename(op), len(sh), len(buf)))
    for old in sorted(glob.glob(os.path.join(cert_dir, "real2_r6_s*.json.gz"))):
        if os.path.basename(old) not in {w[0] for w in written}:
            os.remove(old)
    return written


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    ap.add_argument("--w-budget", type=float, default=5.0)
    ap.add_argument("--t-budget", type=float, default=28.0)
    ap.add_argument("--node-cap", type=int, default=8000)
    ap.add_argument("--max-gd", type=int, default=2)
    ap.add_argument("--n-pool", type=int, default=2600)
    ap.add_argument("--seed-off", type=int, default=17)
    ap.add_argument("--pass-tag", type=str, default="p1")
    args = ap.parse_args()
    assert 1 <= args.procs <= 6

    geo = VR.build_real2_geo()
    bperms = geo["bperms"]
    def canon(idx):
        return min(tuple(sorted(bp[b] for b in idx)) for bp in bperms)
    def osz(idx):
        return len({tuple(sorted(bp[b] for b in idx)) for bp in bperms})

    # Load existing R4 real2 cert orbits (skip!)
    r4_done = set()
    for p in sorted(glob.glob(os.path.join(R4, "certs", "cert_real*.json"))):
        d = json.load(open(p))
        if "idx" in d:
            r4_done.add(canon(d["idx"]))
    # Also load R6 already-saved real2 certs
    entries = {}
    for p in sorted(glob.glob(os.path.join(R6, "certs", "real2_r6_s*.json.gz"))):
        d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        for e in d["entries"]:
            entries[canon(e["idx"])] = e

    rows = [json.loads(l) for l in open(os.path.join(R4, "results", "real2_orbits.jsonl"))]
    todo = []; seen_q = set()
    for r in rows:
        idx = sorted(r["idx"]); co = canon(idx)
        if co in r4_done or co in entries or co in seen_q:
            continue
        seen_q.add(co)
        m = len(idx); K = 44 // m
        assert K == r["target"], f"target mismatch {r}"
        todo.append((0 if r["status"]=="dead_at_I" else 1, m, r["tag"], idx,
                     (r["tag"], idx, m, K, osz(idx), r["status"],
                      args.w_budget, args.t_budget, args.node_cap, args.max_gd, args.n_pool, args.seed_off)))
    todo.sort()
    targs = [x[4] for x in todo]
    print(f"=== real2 pure-Z R6 [{args.pass_tag}]: {len(targs)} tasks (r4_certs={len(r4_done)}, r6_done={len(entries)}) ===", flush=True)
    if not targs: return

    t0 = time.time(); hc = Counter(); infos = []; tnd = 0; tng = 0
    with Pool(args.procs, initializer=_init) as pool:
        for i, (info, ent) in enumerate(pool.imap_unordered(_work, targs), 1):
            infos.append(info); hc[info["tier"]] += 1
            if ent is not None:
                entries[canon(ent["idx"])] = ent
                tnd += info.get("nodes", 0); tng += info.get("nG", 0)
            if i % 10 == 0 or i == len(targs):
                print(f"  [real2_{args.pass_tag}] {i}/{len(targs)} ({time.time()-t0:.1f}s) "
                      f"{dict(hc)} r6_tot={len(entries)} nodes={tnd} nG={tng}", flush=True)
    sh = save_real2_shards(entries, level=9)
    open(os.path.join(R6, "results", f"real2_r6_{args.pass_tag}.jsonl"), "w").write(
        "".join(json.dumps(x)+"\n" for x in sorted(infos, key=lambda x: (x["m"], x["tag"], x["idx"])))
    )
    print(f"DONE real2_{args.pass_tag} in {time.time()-t0:.1f}s: r6={len(entries)} shards={sh}", flush=True)


if __name__ == "__main__":
    main()
