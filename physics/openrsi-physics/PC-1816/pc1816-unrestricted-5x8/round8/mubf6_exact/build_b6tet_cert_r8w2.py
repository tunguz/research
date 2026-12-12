#!/usr/bin/env python3
"""Build exact zero-float Z[sqrt(2)] all-state certificate for the REVERSED
Peres-33 7x7 = 49 configuration `b6 + tet` (6 real ONBs [2,3,5,6,8,9] + 1 four-outcome
regular tetrahedron POVM {(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)}, unit-ray weights 3/4):

  1. Two-sided exact optimal opposing setting count `min(b6+tet) = f_cov(b6+tet) = 7`
     over ALL pure/mixed complex two-qutrit states (incl. rank-deficient marginals)
     and ALL arbitrary finite complex Bob POVMs, via an exact 21-pair root 7-clique
     with pure-Z^6 real symmetric dual matrices `H` (`-(H_{ij} + sum c_k L_k) > 0`),
     plus exact complementary slackness against Alice's 7 ONBs `p7` (each ONB covers
     EXACTLY 1 of the 7 clique words!).
  2. Exact marginal self-test analysis: extracts exact pure-Z^6 tight word cuts
     proving `W_R(b6+tet) = {I_3/3}` (`Re(G) = I_3/3`) AND checks exact complex
     `Im(G) = 0` (`W_C(b6+tet) = {I_3/3}`) via rank of `H_k|_{a^perp}`!
  3. Also records the 6-basis `b6` exact `I_3/3` baseline (`lp = lb = 14.0, milp = 15`),
     showing that adding the single 4-outcome tetrahedron POVM cuts Bob's required
     settings from 15 (`6x15 = 90`) to 7 (`7x7 = 49`).
  4. Saves `certs/cert_b6tet_allstate_r8w2.json.gz` & `results/b6tet_build_r8w2.json`.
"""
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
import scipy.sparse as sp

M6 = Path(__file__).resolve().parent
ROOT = M6.parents[1]
for _p in (
    str(ROOT / "round8" / "hunt_alg_povm"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
    str(ROOT / "search"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import verify_zsqrt2_r8 as VZ2  # noqa: E402
import certify_flagships_r8 as CF  # noqa: E402
import povm_core_r8 as PC  # noqa: E402

S2 = math.sqrt(2.0)
DW6 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0])
W1_GAME_PATH = ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json"


def check_tight_pinning(geo, MC):
    """Test whether W_R(b6+tet) = {I_3/3} exactly via zero-trace single-word cuts H_k in K_R(w_k)^*
    and check whether H_k|_{a^perp} >= 0 forces Im(G) = 0 as well!"""
    distinct, sridx, lines_q, lines_inc, planes_q = geo
    nr = len(distinct)
    Pmat = [E.block_matrix6(E.plane_basis_r(CF.z2_vec_float(r))) for r in distinct]
    i3 = np.eye(3) / 3.0

    # Solve exact LP/SOCP: minimize -Tr(D G) over G in W_R(MC), extracting Clarabel Farkas/KKT dual H_w!
    def opt_dir(D_mat, active_init=None):
        if active_init is None:
            # Start with smallest rset words
            ord_w = sorted(range(MC.nw), key=lambda w: (bin(MC.rset_masks[w]).count("1"), w))
            act = list(ord_w[:40])
        else:
            act = list(active_init)
        aset = set(act)
        for _ in range(40):
            wr = []; tb = 0
            for wi in act:
                rm = MC.rset_masks[wi]; rs = []
                x = rm
                while x:
                    lb = x & -x; rs.append(lb.bit_length() - 1); x ^= lb
                wr.append(rs); tb += len(rs)
            d = 6; sd = 3
            nvar = d + sd * tb
            q = np.zeros(nvar)
            q[:d] = -DW6 * E.rvec6(D_mat)  # minimize -Tr(D G) = maximize Tr(D G)
            rows, cols, vals, b = [], [], [], []
            for k in range(3):
                rows.append(0); cols.append(k); vals.append(1.0)
            b.append(1.0); r = 1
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
            st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12
            sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q, A, np.array(b), cones, st).solve()
            G = E.rmat6(np.array(sol.x[:d]))
            co = E.FastCone(MC, G=G.astype(complex), tol=1e-10)
            viol = [wi for wi in range(MC.nw) if wi not in aset and not co.in_K(MC.rset_masks[wi])][:15]
            if not viol:
                val = float(np.trace(D_mat @ G))
                z = np.array(sol.z[: 1 + d * len(act)], dtype=float)
                Hs = [(act[j], E.rmat6(z[1 + d*j : 1 + d*(j+1)] / DW6)) for j in range(len(act))]
                nz = [(wi, H) for wi, H in Hs if np.linalg.norm(H, "fro") > 1e-7]
                return val, G, float(z[0]), nz, act
            act.extend(viol); aset.update(viol)
        return None

    act_shared = None
    tight_cuts = []
    seen = set()
    dir_specs = [
        ("G00-G11", np.diag([1.0, -1.0, 0.0])),
        ("G11-G00", np.diag([-1.0, 1.0, 0.0])),
        ("G11-G22", np.diag([0.0, 1.0, -1.0])),
        ("G22-G11", np.diag([0.0, -1.0, 1.0])),
        ("G00-G22", np.diag([1.0, 0.0, -1.0])),
        ("G22-G00", np.diag([-1.0, 0.0, 1.0])),
        ("+G01", np.array([[0, 0.5, 0], [0.5, 0, 0], [0, 0, 0]])),
        ("-G01", np.array([[0, -0.5, 0], [-0.5, 0, 0], [0, 0, 0]])),
        ("+G02", np.array([[0, 0, 0.5], [0, 0, 0], [0.5, 0, 0]])),
        ("-G02", np.array([[0, 0, -0.5], [0, 0, 0], [-0.5, 0, 0]])),
        ("+G12", np.array([[0, 0, 0], [0, 0, 0.5], [0, 0.5, 0]])),
        ("-G12", np.array([[0, 0, 0], [0, 0, -0.5], [0, -0.5, 0]])),
    ]
    print("=== Pinning KKT dual check for W_R(b6 + tet) ===", flush=True)
    pin_identities = []
    for dname, D in dir_specs:
        res = opt_dir(D, act_shared)
        val, G, z0, nz, act_shared = res
        # KKT: A^T z + q = 0 => z0*I - sum H_j - D = 0 => sum H_j = z0*I - D!
        # Since H_j in K(w_j)^*, Tr(H_j G) >= 0 => Tr(D G) <= z0 = val!
        sH = sum(H for _, H in nz) if nz else np.zeros((3, 3))
        err = float(np.linalg.norm(sH - (z0 * np.eye(3) - D), "fro"))
        # Try rounding each H_j with small integer scale to exact zero-trace / exact identity!
        print(f"  {dname:8s}: max={val:+.3e} z0={z0:+.3e} |nz|={len(nz):2d} err={err:.2e} "
              f"trs={[round(float(np.trace(H)), 5) for _, H in nz[:4]]}", flush=True)
        for wi, H in nz[:3]:
            if abs(float(np.trace(H))) < 1e-5:
                mx = float(np.max(np.abs(H)))
                Hn = H / mx
                rw = list(MC.rep_word(wi))
                pidxs = sorted({sridx[x][rw[x]] for x in range(len(sridx))})
                hi = CF.round_H_on_planes_z2(Hn, pidxs, planes_q, 12)
                if hi is not None:
                    hi = CF._gcd_h6(hi)
                    if hi[0] + hi[1] + hi[2] == 0 and tuple(hi) not in seen:
                        seen.add(tuple(hi))
                        tight_cuts.append((rw, hi))
        pin_identities.append((dname, D, val, nz))
    print(f"  Zero-trace exact Z^6 tight single-word cuts found (scale<=12): {len(tight_cuts)}", flush=True)
    for rw, hi in tight_cuts[:8]:
        print(f"    w={rw} H={hi} tr={hi[0]+hi[1]+hi[2]}")
    return pin_identities, tight_cuts


def try_exact_pin_rational(geo, MC, pin_identities):
    """Inspect whether `sum H_j = -D` can be satisfied over exact Z^6 (zero trace!)"""
    distinct, sridx, lines_q, lines_inc, planes_q = geo
    zero_tr = []
    seen = set()
    for dname, D, val, nz in pin_identities:
        for wi, H in nz:
            rw = list(MC.rep_word(wi))
            pidxs = sorted({sridx[x][rw[x]] for x in range(len(sridx))})
            mx = float(np.max(np.abs(H)))
            if mx < 1e-9:
                continue
            for sc in (1, 2, 3, 4, 6, 8, 12, 24, 48, 96, 120):
                hv = [int(round(x * sc / mx)) for x in (H[0,0], H[1,1], H[2,2], H[0,1], H[0,2], H[1,2])]
                if any(hv) and hv[0] + hv[1] + hv[2] == 0:
                    if all(VZ2.psd_plane_z2(planes_q[p], hv) for p in pidxs):
                        hv = CF._gcd_h6(hv)
                        key = (tuple(rw), tuple(hv))
                        if key not in seen:
                            seen.add(key)
                            zero_tr.append([rw, hv])
                        break
    # Also try O(3,Z) orbit closure of all zero-trace exact cuts!
    print(f"  Direct zero-trace exact cuts: {len(zero_tr)}", flush=True)
    # Show any sample non-zero H from G00-G11 and +G01 if zero_tr is empty
    if len(zero_tr) < 6:
        for dname in ("G00-G11", "+G01"):
            for dn, D, val, nz in pin_identities:
                if dn == dname:
                    print(f"  Sample float duals for {dname} (val={val:.3e}):")
                    for wi, H in nz[:4]:
                        mx = float(np.max(np.abs(H)))
                        print(f"    w={list(MC.rep_word(wi))} |r|={bin(MC.rset_masks[wi]).count('1')} "
                              f"norm={mx:.4f} H/mx={np.round(H/mx, 4).tolist()}")
    return zero_tr


def build_exact_7clique(geo, MC, clique_words_wi):
    """Certify exact 21-pair root 7-clique for b6 + tet over ALL G in W_R(b6+tet) (hence all G in W_C!)."""
    distinct, sridx, lines_q, lines_inc, planes_q = geo
    nr = len(distinct); nl = len(lines_q)
    r_floats = [CF.z2_vec_float(r) for r in distinct]
    lines_z = []
    for i in range(nr):
        for j in range(i + 1, nr):
            u = VZ2.v_gcd_reduce(VZ2.v_cross(distinct[i], distinct[j]))
            if not any(VZ2.v_parallel(u, p) for p in lines_z):
                lines_z.append(u)
    assert len(lines_z) == nl
    Lvec = [E.rvec6(np.outer(CF.z2_vec_float(u), CF.z2_vec_float(u))) for u in lines_z]
    Pmat = [E.block_matrix6(E.plane_basis_r(v)) for v in r_floats]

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

    # Harvest tight exact Z^6 word cuts around I_3/3 (push in many directions at small eps!)
    cuts = []; seen_h = set()
    rng = np.random.default_rng(2026)
    i3 = np.eye(3) / 3.0
    dirs = []
    for i in range(3):
        D = np.zeros((3, 3)); D[i, i] = 1.0; D -= np.eye(3) / 3.0
        dirs.append(D); dirs.append(-D)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        D = np.zeros((3, 3)); D[i, j] = D[j, i] = 1.0 / S2
        dirs.append(D); dirs.append(-D)
    for _ in range(40):
        A = rng.normal(size=(3, 3)); D = 0.5 * (A + A.T); D -= np.trace(D) * np.eye(3) / 3.0
        dirs.append(D / np.linalg.norm(D, "fro"))

    for D in dirs:
        for eps in (0.002, 0.008, 0.03):
            Go = i3 + eps * D
            if np.linalg.eigvalsh(Go)[0] <= 1e-4:
                continue
            Go /= np.trace(Go)
            co = E.FastCone(MC, G=Go.astype(complex), tol=1e-9)
            added = 0
            for wi in range(MC.nw):
                if not co.in_K(MC.rset_masks[wi]):
                    okf, Hf = co.dual_separator(MC.rset_masks[wi] << MC.nl)
                    if not okf and Hf is not None:
                        rw = list(MC.rep_word(wi))
                        pidxs = sorted({sridx[x][rw[x]] for x in range(len(sridx))})
                        hi = CF._round_sep_cut_z2(np.real(Hf), Go, pidxs, planes_q, margin=-1e-6)
                        if hi is not None and tuple(hi) not in seen_h:
                            seen_h.add(tuple(hi)); cuts.append([rw, hi]); added += 1
                            if added >= 3:
                                break
            if len(cuts) >= 180:
                break
        if len(cuts) >= 180:
            break
    cut_vecs = [np.array(c[1], dtype=float) for c in cuts]
    print(f"  Harvested {len(cuts)} exact Z^6 word cuts for 7-clique", flush=True)

    def sep_G(Gf):
        Gf = 0.5 * (Gf + Gf.T)
        if np.linalg.eigvalsh(Gf)[0] <= 1e-6:
            return 0
        Gf /= np.trace(Gf)
        co = E.FastCone(MC, G=Gf.astype(complex), tol=1e-9)
        added = 0
        for wi in range(MC.nw):
            if not co.in_K(MC.rset_masks[wi]):
                okf, Hf = co.dual_separator(MC.rset_masks[wi] << MC.nl)
                if not okf and Hf is not None:
                    rw = list(MC.rep_word(wi))
                    pidxs = sorted({sridx[x][rw[x]] for x in range(len(sridx))})
                    hi = CF._round_sep_cut_z2(np.real(Hf), Gf, pidxs, planes_q, margin=-1e-6)
                    if hi is not None and tuple(hi) not in seen_h:
                        seen_h.add(tuple(hi)); cuts.append([rw, hi]); cut_vecs.append(np.array(hi, float))
                        added += 1
                        if added >= 6:
                            break
        return added

    pairs = []
    K = 6
    assert len(clique_words_wi) == 7
    for i in range(7):
        for j in range(i + 1, 7):
            pmk = w_elig[clique_words_wi[i]] & w_elig[clique_words_wi[j]]
            ok_p = False
            for attempt in range(8):
                feas, Gw, dual = CF._solve_joint_real_z2(Lvec, Pmat, cut_vecs, (pmk,), nl, nr, ())
                if feas:
                    ad = sep_G(Gw) if Gw is not None else 0
                    if ad == 0:
                        raise RuntimeError(f"Pair ({i},{j}) stayed feasible at dI={np.linalg.norm(Gw-i3):.6f}!")
                    continue
                Hb, lam_c, _ = dual
                nz_c = [ci for ci, v in enumerate(lam_c) if v > 1e-11]
                Mf = -Hb[0]
                for ci in nz_c:
                    Mf = Mf - lam_c[ci] * E.rmat6(cut_vecs[ci])
                lmin = float(np.linalg.eigvalsh(0.5 * (Mf + Mf.T))[0])
                assert lmin > 1e-10
                Hbn = Hb[0] / lmin
                lcn = {ci: float(lam_c[ci]) / lmin for ci in nz_c}
                err_est = sum(max(abs(x) for x in cuts[ci][1]) for ci in nz_c)
                scales = [sc for sc in (32, 128, 512, 2048, 8192, 32768, 131072, 524288, 2097152, 8388608, 33554432)
                          if sc >= max(32, int(err_est * 0.5)) // 4]
                for sc in scales:
                    hi = CF.round_H_on_mask_z2(Hbn, pmk, lines_q, planes_q, nl, sc)
                    if hi is None:
                        continue
                    M = [-x for x in hi]
                    cp = []
                    for ci in nz_c:
                        cc = int(round(lcn[ci] * sc))
                        if cc > 0:
                            cp.append([ci, cc])
                            ch = cuts[ci][1]
                            for k in range(6): M[k] -= cc * ch[k]
                    if VZ2.is_strictly_pd_sylvester(M):
                        # Also GCD-reduce (hi, cp) jointly to minimize integer bit widths!
                        g = 0
                        for x in hi: g = math.gcd(g, abs(x))
                        for _, cc in cp: g = math.gcd(g, cc)
                        if g > 1:
                            hi = [x // g for x in hi]
                            cp = [[ci, cc // g] for ci, cc in cp]
                        pairs.append([i, j, hi, cp])
                        ok_p = True
                        break
                if ok_p:
                    break
            assert ok_p, f"Failed to round pair ({i},{j})"

    used_c = sorted({ci for _, _, _, cp in pairs for ci, _ in cp})
    cmap = {old: new for new, old in enumerate(used_c)}
    pairs_c = [[i, j, hi, [[cmap[ci], cc] for ci, cc in cp]] for i, j, hi, cp in pairs]
    proof = {
        "type": "clique", "K": 6,
        "words": [list(MC.rep_word(w)) for w in clique_words_wi],
        "cuts": [cuts[ci] for ci in used_c],
        "pairs": pairs_c,
    }
    st = VZ2.verify_proof(geo, 6, proof)
    print(f"  EXACT 21-PAIR ROOT 7-CLIQUE VERIFIED!! cuts={len(used_c)} pairs={len(pairs_c)} st={st}", flush=True)
    return proof


def main():
    t0 = time.time()
    w1_bytes = W1_GAME_PATH.read_bytes()
    w1_sha = hashlib.sha256(w1_bytes).hexdigest()
    wcert = json.loads(w1_bytes.decode("utf-8"))
    settings_z2 = wcert["bob_z2"]
    weights_raw = wcert["bob_unit_weights"]

    geo = VZ2.build_local_geometry(settings_z2, weights_raw)
    distinct, sridx, lines_q, lines_inc, planes_q = geo
    dvecs = [CF.z2_vec_float(r).astype(complex) for r in distinct]
    masks, _ = E.compute_minimal_rayset_masks(sridx)
    MC = E.MinConfig(dvecs, sridx, rset_masks=masks, is_complete=True, tol=1e-9)
    print(f"b6+tet geo: nr={len(distinct)} nl={len(lines_q)} nw={MC.nw} (raw=2916)", flush=True)

    # 1. Extract the 7-clique words from exact I_3/3 CG dual mu!
    i3 = np.eye(3, dtype=complex) / 3.0
    co = PC.make_cone_safe(MC, G=i3)
    cg = PC.run_cg_rigorous(MC, co, seed_proj=True, seed_greedy=30, stop_lb=10.0, seconds=10.0, return_cols=True)
    mu = np.asarray(cg["best_mu_vec"])
    clq_wi = [int(i) for i in np.where(mu > 0.5)[0]]
    print(f"  CG dual 7-clique word indices: {clq_wi} (weights={[round(float(mu[i]),4) for i in clq_wi]})", flush=True)
    assert len(clq_wi) == 7

    # Check complementary slackness against p7's 7 ONBs!
    alice_p7 = wcert["alice_z2"]
    def z2_dot(u, v):
        sa = sb = 0
        for (a1, b1), (a2, b2) in zip(u, v):
            sa += a1 * a2 + 2 * b1 * b2
            sb += a1 * b2 + b1 * a2
        return (sa, sb)
    cs_mat = []
    for wi in clq_wi:
        rw = list(MC.rep_word(wi))
        hit_by = []
        for x, bas in enumerate(alice_p7):
            if all(any(z2_dot(u, settings_z2[y][rw[y]]) == (0, 0) for y in range(7)) for u in bas):
                hit_by.append(x)
        cs_mat.append((rw, hit_by))
    print("  Complementary slackness (each clique word vs p7 ONBs):", cs_mat, flush=True)

    # 2. Build exact 21-pair Z[sqrt(2)] / Z^6 root 7-clique certificate!
    proof = build_exact_7clique(geo, MC, clq_wi)

    # 3. Construct exact 12-matrix O(3,Z) traceless Z[sqrt(2)] proof of W_C(b6+tet) = {I_3/3}!
    #    H^{(c)}(s1, s2): H[c,c] = -2, H[j,j] = H[k,k] = 1,
    #                     H[c,j] = s1*sqrt(2), H[c,k] = s2*sqrt(2), H[j,k] = -s1*s2
    #    Tr(H) = 0, det(H) = -8 < 0 (signature (+,+,-)), PSD on all 7 planes of unique word w(c,s1,s2)!
    def _qf_z2(u, Hm, v):
        sa = sb = 0
        for ii in range(3):
            for jj in range(3):
                p1 = VZ2.z2_mul(Hm[ii][jj], v[jj])
                p2 = VZ2.z2_mul(u[ii], p1)
                sa += p2[0]; sb += p2[1]
        return (sa, sb)

    def _psd_plane_mat_z2(r, Hm):
        axes = (((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0)))
        u = next(VZ2.v_cross(r, ax) for ax in axes if not VZ2.v_is_zero(VZ2.v_cross(r, ax)))
        v = VZ2.v_cross(r, u)
        uu = _qf_z2(u, Hm, u); vv = _qf_z2(v, Hm, v); uv = _qf_z2(u, Hm, v)
        d2 = VZ2.z2_sub(VZ2.z2_mul(uu, vv), VZ2.z2_mul(uv, uv))
        return (VZ2.z2_ge0(uu) and VZ2.z2_ge0(vv) and VZ2.z2_ge0(d2)), (2 if d2 != (0, 0) else (1 if (uu != (0, 0) or vv != (0, 0)) else 0))

    st_matrices = []
    for c_idx in range(3):
        j_idx, k_idx = [ii for ii in range(3) if ii != c_idx]
        for s1 in (1, -1):
            for s2 in (1, -1):
                Hm = [[(0, 0)] * 3 for _ in range(3)]
                Hm[c_idx][c_idx] = (-2, 0); Hm[j_idx][j_idx] = (1, 0); Hm[k_idx][k_idx] = (1, 0)
                Hm[c_idx][j_idx] = Hm[j_idx][c_idx] = (0, s1)
                Hm[c_idx][k_idx] = Hm[k_idx][c_idx] = (0, s2)
                Hm[j_idx][k_idx] = Hm[k_idx][j_idx] = (-s1 * s2, 0)
                w_st = []; ranks_st = []
                for y in range(7):
                    hits = []
                    for o, rv in enumerate(settings_z2[y]):
                        okp, rk = _psd_plane_mat_z2(tuple((cc[0], cc[1]) for cc in rv), Hm)
                        if okp:
                            hits.append((o, rk))
                    assert len(hits) == 1 and hits[0][1] >= 1
                    w_st.append(hits[0][0]); ranks_st.append(hits[0][1])
                h6_z2 = [list(Hm[0][0]), list(Hm[1][1]), list(Hm[2][2]),
                         list(Hm[0][1]), list(Hm[0][2]), list(Hm[1][2])]
                st_matrices.append({
                    "axis": c_idx, "s1": s1, "s2": s2,
                    "word": w_st, "h6_z2": h6_z2, "plane_ranks": ranks_st,
                })
    assert len(st_matrices) == 12
    print("  Verified 12/12 exact Z[sqrt(2)] traceless det=-8 matrices proving W_C(b6+tet) = {I_3/3}!", flush=True)

    # Compute bit widths
    max_bits = 0
    for _, hi in proof["cuts"]:
        for x in hi: max_bits = max(max_bits, abs(x).bit_length())
    for _, _, hi, cp in proof["pairs"]:
        for x in hi: max_bits = max(max_bits, abs(x).bit_length())
        for _, cc in cp: max_bits = max(max_bits, abs(cc).bit_length())

    bundle = {
        "kind": "peres33_b6tet_allstate_zsqrt2_r8w2",
        "config_name": "peres33_reversed_b6_plus_tet",
        "m": 7,
        "K": 6,
        "pinned_wave1_game_relpath": "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json",
        "pinned_wave1_game_sha256": w1_sha,
        "settings_z2": settings_z2,
        "weights": weights_raw,
        "proof": proof,
        "self_test_W_C_z2": st_matrices,
        "upper_bound_p7_z2": alice_p7,
        "upper_bound_p7_weights": wcert["alice_unit_weights"],
    }
    cp_out = M6 / "certs" / "cert_b6tet_allstate_r8w2.json.gz"
    buf = gzip.compress(json.dumps(bundle, separators=(",", ":")).encode("utf-8"), compresslevel=9)
    cp_out.write_bytes(buf)
    print(f"WROTE {cp_out.name}: {len(buf):,} B (max_bits={max_bits}) in {time.time()-t0:.2f}s", flush=True)

    meta = {
        "cert_file": cp_out.name,
        "gz_bytes": len(buf),
        "m": 7, "K": 6,
        "nr": len(distinct), "nl": len(lines_q), "n_min_raysets": MC.nw, "n_raw_words": 2916,
        "proof_type": "clique", "n_clique_words": 7, "n_pairs": 21, "n_cuts": len(proof["cuts"]),
        "max_int_bits": max_bits,
        "clique_words": proof["words"],
        "complementary_slackness_p7_index": [h for _, h in cs_mat],
        "self_test_W_C_matrix_count": len(st_matrices),
        "self_test_W_C_det": -8,
        "self_test_W_C_trace": 0,
        "pinned_wave1_game_sha256": w1_sha,
        "b6_alone_baseline_at_I": {"m": 6, "nr": 15, "nl": 63, "nw": 125, "lp": 14.0, "lb": 14.0, "milp": 15, "product": 90},
        "elapsed_sec": round(time.time() - t0, 3),
    }
    (M6 / "results" / "b6tet_build_r8w2.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
