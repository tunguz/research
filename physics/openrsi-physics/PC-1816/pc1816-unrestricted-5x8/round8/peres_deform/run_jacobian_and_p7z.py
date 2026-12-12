#!/usr/bin/env python3
"""PC-1816 Round 8 Wave 2 (`round8/peres_deform/`):
Coplanarity-variety Jacobians, continuous 1-parameter complex phase family `P7(z)`
(interpolating all-real `Peres-33 7x7 = 49` over Q(sqrt(2)) at z = +-1 and new-in-repo
genuinely-complex `P7(i) 7x7 = 49` over Q(i*sqrt(2)) at z = +-i!), real 1-parameter
`b6(theta) + tet` sweep, and `Peres-33(i)` complex KS / hybrid tuple checks.

Writes:
  - `certs/p7_imag_7x7_game_r8.json` (exact Z[i*sqrt(2)] witness for P7(i) 7x7 = 49)
  - `results/p7_deform_and_jac_r8.json`

Strictly UNTRUSTED offline generator — never imported by `verify_peres_deform_r8.py`.
"""
import hashlib
import itertools
import json
import math
import os
import sys
import time
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "round8" / "synth_cont"))
import common_r8 as C  # noqa: E402

PERES_CERT = ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json"
S2 = math.sqrt(2.0)


def load_peres_cert():
    raw = PERES_CERT.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    d = json.loads(raw.decode("utf-8"))
    return d, sha


def build_p7_z(d, z):
    out = []
    for pv, pw in zip(d["alice_z2"], d["alice_unit_weights"]):
        rows = []
        for v, (wn, wd) in zip(pv, pw):
            rv = np.array([c[0] + c[1] * z * S2 for c in v], dtype=complex)
            rows.append(math.sqrt(wn / wd) * rv / np.linalg.norm(rv))
        out.append(np.array(rows, dtype=complex))
    return out


def build_bob_peres_real(d):
    out = []
    for pv, pw in zip(d["bob_z2"], d["bob_unit_weights"]):
        rows = []
        for v, (wn, wd) in zip(pv, pw):
            rv = np.array([c[0] + c[1] * S2 for c in v], dtype=complex)
            rows.append(math.sqrt(wn / wd) * rv / np.linalg.norm(rv))
        out.append(np.array(rows, dtype=complex))
    return out


def build_p7_imag_cert(d, peres_sha):
    """Build exact Z[i*sqrt(2)] witness for P7(i) 7x7 = 49 (entries [a, b] = a + b*i*sqrt(2))."""
    alice_zi2 = d["alice_z2"]  # literally the same [a, b] pairs, now representing a + b*i*sqrt(2)!
    alice_w = d["alice_unit_weights"]
    # Steered Bob rays r_{y,b} orthogonal to Alice under u^dag r = 0 (so physical F = (r r^dag)^T = r^* r^T):
    # Wait: (1, -1, i*s2)^dag * (0, s2, i) = -s2 + (-i*s2)(i) = -s2 + s2 = 0!
    # Multiply (0, s2, i) by -i -> (0, -i*s2, 1) in Z[i*sqrt(2)]!!
    # Check: (1, -1, i*s2)^dag * (0, -i*s2, 1) = +i*s2 + (-i*s2)(1) = 0!!
    # Check orthogonal partner: (0, 1, -i*s2) in Z[i*sqrt(2)]!
    #   (0, -i*s2, 1)^dag * (0, 1, -i*s2) = (+i*s2)(1) + (1)(-i*s2) = 0!!
    # Check (0, 1, -i*s2) against (1, i*s2, -1): (-i*s2)(1) + (-1)(-i*s2) = 0!!
    # ALL entries of BOTH Alice AND Bob live purely in Z[i*sqrt(2)] (zero extra i needed!!)!
    Z0, Z1, ZM1 = [0, 0], [1, 0], [-1, 0]
    ZI, ZMI = [0, 1], [0, -1]  # +i*sqrt(2), -i*sqrt(2)
    bob_steered_zi2 = [
        # e0 pairs: (0, -i*s2, 1) perp (0, 1, -i*s2), and (0, i*s2, 1) perp (0, 1, i*s2)
        [[Z1, Z0, Z0], [Z0, ZMI, Z1], [Z0, Z1, ZMI]],
        [[Z1, Z0, Z0], [Z0, ZI, Z1],  [Z0, Z1, ZI]],
        # e1 pairs
        [[Z0, Z1, Z0], [ZMI, Z0, Z1], [Z1, Z0, ZMI]],
        [[Z0, Z1, Z0], [ZI, Z0, Z1],  [Z1, Z0, ZI]],
        # e2 pairs
        [[Z0, Z0, Z1], [ZMI, Z1, Z0], [Z1, ZMI, Z0]],
        [[Z0, Z0, Z1], [ZI, Z1, Z0],  [Z1, ZI, Z0]],
        # 4-outcome regular tetrahedron (all-real!)
        [[Z1, Z1, Z1], [Z1, Z1, ZM1], [Z1, ZM1, Z1], [Z1, ZM1, ZM1]],
    ]
    bob_w = [[[1, 1], [1, 1], [1, 1]] for _ in range(6)] + [[[3, 4], [3, 4], [3, 4], [3, 4]]]
    return {
        "kind": "p7_imag_complex_7x7_game_zisqrt2_r8",
        "shape": [7, 7],
        "product": 49,
        "field": "Q(i*sqrt(2))",
        "source_real_cert_sha256": peres_sha,
        "state": "Phi_3 = (|00> + |11> + |22>) / sqrt(3)",
        "marginal_G": "I_3 / 3",
        "vector_encoding": "each entry is [a, b] representing a + b*i*sqrt(2) in Z[i*sqrt(2)]",
        "bob_convention": "steered rays r_{y,b} = v_{y,b}^* so physical Bob effect is F_{y,b} = w_{y,b} (r_{y,b} r_{y,b}^dag)^T / ||r_{y,b}||^2 and P(a,b|x,y) = (1/3) w_a w_b |u_{x,a}^dag r_{y,b}|^2 / (||u||^2 ||r||^2)",
        "weight_encoding": "[num, den] giving positive rational weight w on the normalized rank-1 projector",
        "alice_zi2": alice_zi2,
        "alice_unit_weights": alice_w,
        "bob_steered_zi2": bob_steered_zi2,
        "bob_unit_weights": bob_w,
    }


def compute_stiefel_jacobian(name, rows_list, real_only):
    """Exact analytic tangent-space coplanarity Jacobian on product of ray-projective
    Stiefel manifolds (dim 3o - 6 real; 5o - 9 complex mod U(1)^o ray phases)."""
    m = len(rows_list)
    rays = [(x, a, C.unit_vec(rows_list[x][a])) for x in range(m) for a in range(rows_list[x].shape[0])]
    N = len(rays)
    dist = []
    for _, _, rv in rays:
        if not any(abs(np.vdot(rv, q)) > 1.0 - 1e-9 for q in dist):
            dist.append(rv)
    tris = [
        (i, j, k)
        for i in range(N)
        for j in range(i + 1, N)
        for k in range(j + 1, N)
        if abs(np.linalg.det(np.vstack([rays[i][2], rays[j][2], rays[k][2]]))) < 1e-8
    ]
    lines = []
    for i in range(len(dist)):
        for j in range(i + 1, len(dist)):
            cp = np.cross(dist[i].conj(), dist[j].conj())
            nr = float(np.linalg.norm(cp))
            if nr < 1e-9:
                continue
            lv = cp / nr
            if not any(abs(np.vdot(lv, q)) > 1.0 - 1e-9 for q in lines):
                lines.append(lv)
    hist = {}
    for lv in lines:
        dg = sum(1 for rv in dist if abs(np.vdot(lv, rv)) < 1e-8)
        hist[str(dg)] = hist.get(str(dg), 0) + 1

    t_basis = []
    for x, Ax in enumerate(rows_list):
        o = Ax.shape[0]
        if real_only:
            Ar = Ax.real
            nv = 3 * o
            eqs = []
            for p in range(3):
                for q in range(p, 3):
                    row = np.zeros(nv)
                    for a in range(o):
                        row[3 * a + p] += Ar[a, q]
                        row[3 * a + q] += Ar[a, p]
                    eqs.append(row)
            _, svM, Vt = np.linalg.svd(np.array(eqs), full_matrices=True)
            rkM = int(np.sum(svM > 1e-10))
            Btan = [v.reshape(o, 3).astype(complex) for v in Vt[rkM:]]
        else:
            nv = 6 * o
            M = np.zeros((9 + o, nv))
            for idx in range(nv):
                dA = np.zeros((o, 3), dtype=complex)
                if idx < 3 * o:
                    dA.ravel()[idx] = 1.0
                else:
                    dA.ravel()[idx - 3 * o] = 1j
                D = dA.T @ Ax.conj() + Ax.T @ dA.conj()
                r_i = 0
                for p in range(3):
                    M[r_i, idx] = D[p, p].real
                    r_i += 1
                for p in range(3):
                    for q in range(p + 1, 3):
                        M[r_i, idx] = D[p, q].real
                        r_i += 1
                        M[r_i, idx] = D[p, q].imag
                        r_i += 1
                for a in range(o):
                    M[9 + a, idx] = np.vdot(Ax[a], dA[a]).imag
            _, svM, Vt = np.linalg.svd(M, full_matrices=True)
            rkM = int(np.sum(svM > 1e-10))
            Btan = [(v[:3 * o] + 1j * v[3 * o:]).reshape(o, 3) for v in Vt[rkM:]]
        t_basis.append(Btan)

    npar = sum(len(b) for b in t_basis)
    gauge = 3 if real_only else 8
    J = np.zeros((len(tris) * (1 if real_only else 2), npar))
    col = 0
    for x in range(m):
        for dA in t_basis[x]:
            vals = []
            for i, j, k in tris:
                xi, ai, _ = rays[i]
                xj, aj, _ = rays[j]
                xk, ak, _ = rays[k]
                ui, uj, uk = rows_list[xi][ai], rows_list[xj][aj], rows_list[xk][ak]
                dd = 0j
                if xi == x:
                    dd += np.linalg.det(np.vstack([dA[ai], uj, uk]))
                if xj == x:
                    dd += np.linalg.det(np.vstack([ui, dA[aj], uk]))
                if xk == x:
                    dd += np.linalg.det(np.vstack([ui, uj, dA[ak]]))
                if real_only:
                    vals.append(dd.real)
                else:
                    vals.extend([dd.real, dd.imag])
            J[:, col] = vals
            col += 1
    sv = np.linalg.svd(J, compute_uv=False)
    rk = int(np.sum(sv > 1e-7))
    null = npar - rk
    return {
        "name": name,
        "real_only": real_only,
        "m": m,
        "outcomes": [A.shape[0] for A in rows_list],
        "n_total_outcomes": N,
        "n_distinct_rays": len(dist),
        "n_special_lines": len(lines),
        "line_deg_hist": dict(sorted(hist.items(), key=lambda kv: int(kv[0]))),
        "n_coplanar_triples": len(tris),
        "ambient_tangent_dim": npar,
        "jacobian_rank": rk,
        "total_null_dim": null,
        "global_gauge_dim": gauge,
        "nontrivial_deform_dim": null - gauge,
        "sv_last_nonzero": float(f"{sv[rk - 1]:.3e}") if rk > 0 else 0.0,
        "sv_first_zero": float(f"{sv[rk]:.3e}") if rk < len(sv) else 0.0,
    }


def main():
    t0 = time.time()
    (HERE / "certs").mkdir(parents=True, exist_ok=True)
    (HERE / "results").mkdir(parents=True, exist_ok=True)
    d, peres_sha = load_peres_cert()

    A0 = build_p7_z(d, 1.0 + 0j)
    B0 = build_bob_peres_real(d)
    Ai = build_p7_z(d, 1j)

    # Save exact P7(i) Z[i*sqrt(2)] cert
    cert_i = build_p7_imag_cert(d, peres_sha)
    cert_i_path = HERE / "certs" / "p7_imag_7x7_game_r8.json"
    cert_i_path.write_text(json.dumps(cert_i, indent=2) + "\n", encoding="utf-8")

    Bi = []
    for pv, pw in zip(cert_i["bob_steered_zi2"], cert_i["bob_unit_weights"]):
        rows = []
        for v, (wn, wd) in zip(pv, pw):
            rv = np.array([c[0] + c[1] * 1j * S2 for c in v], dtype=complex)
            rows.append(math.sqrt(wn / wd) * rv / np.linalg.norm(rv))
        Bi.append(np.array(rows, dtype=complex).conj())

    chk_fwd = C.check_game_exact_float(Ai, Bi, zero_tol=1e-11)
    chk_rev = C.check_game_exact_float(Bi, Ai, zero_tol=1e-11)
    assert chk_fwd["uncovered"] == 0 and chk_rev["uncovered"] == 0
    drop1_bob = [C.check_game_exact_float(Ai, [Bi[j] for j in range(7) if j != y], zero_tol=1e-11)["uncovered"] for y in range(7)]
    print(f"[P7(i) 7x7=49] fwd={chk_fwd['uncovered']}/2187 rev={chk_rev['uncovered']}/2916 "
          f"drop1_bob={drop1_bob} max_z={chk_fwd['max_zero_amp']:.2e}", flush=True)

    # 1. Coplanarity Jacobians
    jacs = [
        compute_stiefel_jacobian("p7_real", A0, True),
        compute_stiefel_jacobian("p7_complex", A0, False),
        compute_stiefel_jacobian("p7_imag_complex", Ai, False),
        compute_stiefel_jacobian("b6_real", B0[:6], True),
        compute_stiefel_jacobian("b6_complex", B0[:6], False),
        compute_stiefel_jacobian("b6_plus_tet_real", B0, True),
        compute_stiefel_jacobian("b6_plus_tet_complex", B0, False),
        compute_stiefel_jacobian("b6i_plus_tet_complex", Bi, False),
    ]
    for j in jacs:
        print(f"  [JAC {j['name']:22s}] N={j['n_total_outcomes']}(dist={j['n_distinct_rays']}) "
              f"lines={j['n_special_lines']} tris={j['n_coplanar_triples']:3d} "
              f"dim={j['ambient_tangent_dim']:2d} rk={j['jacobian_rank']:2d} "
              f"null={j['total_null_dim']:2d} g={j['global_gauge_dim']} NONTRIV={j['nontrivial_deform_dim']:2d} "
              f"({j['sv_last_nonzero']:.2e}/{j['sv_first_zero']:.2e})", flush=True)

    # 2. Sweep P7(delta) across 13 angles in [0, pi]
    tet_c = np.array([math.sqrt(0.75) * C.unit_vec(v) for v in [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]], complex).conj()
    angles = [
        0.0, math.pi/12, math.pi/6, 0.37123456, math.pi/4, math.pi/3,
        1.12345678, math.pi/2, 2*math.pi/3, 3*math.pi/4, 5*math.pi/6, math.pi,
    ]
    p7_sweep = []
    for dlt in angles:
        z = np.exp(1j * dlt)
        Ad = build_p7_z(d, z)
        rf = np.vstack(Ad)
        G2 = np.abs(rf @ rf.conj().T) ** 2
        n_orth = int(np.sum(G2 < 1e-11)) // 2
        n_ov_vals = len({round(float(x), 7) for x in G2.ravel()})
        max_im_b = max(
            abs((np.vdot(Ad[1][a], Ad[3][b]) * np.vdot(Ad[3][b], Ad[5][c]) * np.vdot(Ad[5][c], Ad[1][a])).imag)
            for a in range(3) for b in range(3) for c in range(3)
        )
        # Universal 4-POVM cover (3 five-outcome + 1 tetrahedron)
        B4 = []
        for perm in ((0,1,2), (1,2,0), (2,0,1)):
            def pv(x, y, zz):
                arr = [0j, 0j, 0j]; arr[perm[0]] = x; arr[perm[1]] = y; arr[perm[2]] = zz; return np.array(arr)
            P = np.array([pv(1,0,0)] + [math.sqrt(0.5) * C.unit_vec(v) for v in (
                pv(0, S2, z), pv(0, S2, -z), pv(0, 1, z.conj() * S2), pv(0, 1, -z.conj() * S2)
            )])
            B4.append(P.conj())
        B4.append(tet_c)
        chk4 = C.check_game_exact_float(Ad, B4, zero_tol=1e-11)
        # Count ONBs inside special lines + evaluate LP*(P7(delta), I3/3) and diag(0.3,0.3,0.4)
        lp_i = C.eval_lp_general_povm(Ad, max_iter=45, time_cap=2.0)
        lp_nm = C.eval_lp_general_povm(Ad, G=np.diag([0.3, 0.3, 0.4]), max_iter=30, time_cap=1.5)
        _, _, lines, _ = C.build_mc_from_povm_rows(Ad, ray_tol=1e-8, line_tol=1e-8)
        Lm = np.array(lines)
        OL = np.abs(Lm @ Lm.conj().T) < 1e-9
        nl = len(lines)
        n_onbs_lines = sum(
            1 for i in range(nl) for j in range(i+1, nl) if OL[i, j]
            for k in range(j+1, nl) if OL[i, k] and OL[j, k]
        )
        # Count 2-ray & 3-ray mixtures inside {v+, v-, w+, w-} (e0 perp)
        s4 = [C.unit_vec([0, S2, z]), C.unit_vec([0, S2, -z]),
              C.unit_vec([0, 1, z.conj()*S2]), C.unit_vec([0, 1, -z.conj()*S2])]
        n2r = 0; n3r = 0
        for ksz in (2, 3):
            for comb in itertools.combinations(range(4), ksz):
                M2 = np.zeros((4, ksz))
                for kk, ci in enumerate(comb):
                    uu = s4[ci][1:]
                    M2[0,kk] = abs(uu[0])**2; M2[1,kk] = abs(uu[1])**2
                    M2[2,kk] = (uu[0]*uu[1].conj()).real; M2[3,kk] = (uu[0]*uu[1].conj()).imag
                ws, *_ = np.linalg.lstsq(M2, np.array([1.0, 1.0, 0.0, 0.0]), rcond=None)
                if np.linalg.norm(M2 @ ws - np.array([1.0, 1.0, 0.0, 0.0])) < 1e-9 and np.all(ws > 1e-6):
                    if ksz == 2: n2r += 1
                    else: n3r += 1
        rec = {
            "delta_rad": round(dlt, 8),
            "delta_over_pi": round(dlt / math.pi, 6),
            "is_z4_eq_1": bool(abs((z ** 4) - 1.0) < 1e-9),
            "n_rays": lp_i["n_rays"],
            "n_lines": lp_i["n_lines"],
            "n_orth_pairs": n_orth,
            "n_distinct_sq_overlaps": n_ov_vals,
            "max_im_bargmann_135": round(max_im_b, 8),
            "n_onbs_in_lines": n_onbs_lines,
            "e0_plane_2ray_pairs": n2r,
            "e0_plane_3ray_trines": n3r,
            "four_povm_uncovered": chk4["uncovered"],
            "four_povm_max_z": float(f"{chk4['max_zero_amp']:.3e}"),
            "four_povm_comp_err": float(f"{chk4['bob_comp_err']:.3e}"),
            "at_I3_in_W": lp_i["in_W"],
            "at_I3_lp": round(lp_i["lp_val"], 6) if lp_i["lp_val"] is not None else None,
            "at_I3_lb": round(lp_i["farley_lb"], 6) if lp_i["farley_lb"] is not None else None,
            "at_diag334_in_W": lp_nm["in_W"],
        }
        p7_sweep.append(rec)
        print(f"  [P7(d={rec['delta_over_pi']:.4f}pi)] lines={rec['n_lines']} onbs={n_onbs_lines} "
              f"2r/3r={n2r}/{n3r} imB={max_im_b:.5f} ovs={n_ov_vals} 4p_unc={chk4['uncovered']} "
              f"I3: inW={rec['at_I3_in_W']} lp={rec['at_I3_lp']} d334={rec['at_diag334_in_W']}", flush=True)

    # 3. Real 1-parameter symmetric deformation `b6(theta) + tet` (exact Peres at tan(theta) = sqrt(2))
    th_peres = math.atan(S2)
    b6_sweep = []
    for nm, th in [("pi/6", math.pi/6), ("pi/5", math.pi/5), ("pi/4", math.pi/4),
                   ("atan(sqrt2)", th_peres), ("1.05", 1.05), ("pi/3", math.pi/3), ("1.25", 1.25)]:
        c, s = math.cos(th), math.sin(th)
        bt = [
            np.array([[1,0,0],[0,c,s],[0,-s,c]], complex),
            np.array([[1,0,0],[0,s,c],[0,-c,s]], complex),
            np.array([[0,1,0],[c,0,s],[-s,0,c]], complex),
            np.array([[0,1,0],[s,0,c],[-c,0,s]], complex),
            np.array([[0,0,1],[c,s,0],[-s,c,0]], complex),
            np.array([[0,0,1],[s,c,0],[-c,s,0]], complex),
            np.array([math.sqrt(0.75)*C.unit_vec(v) for v in [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]], complex),
        ]
        # Note 3^6 * 4 = 2916 words -> passes max_exact=4500!
        lp_b = C.eval_lp_general_povm(bt, max_iter=55, time_cap=4.0)
        b6_sweep.append({
            "label": nm,
            "theta_rad": round(th, 8),
            "tan_theta": round(math.tan(th), 6),
            "is_peres": abs(th - th_peres) < 1e-9,
            "n_rays": lp_b["n_rays"],
            "n_lines": lp_b["n_lines"],
            "in_W": lp_b["in_W"],
            "lp": round(lp_b["lp_val"], 6) if lp_b["lp_val"] is not None else None,
            "lb": round(lp_b["farley_lb"], 6) if lp_b["farley_lb"] is not None else None,
        })
        print(f"  [b6+tet({nm:11s})] rays={lp_b['n_rays']} lines={lp_b['n_lines']} "
              f"inW={lp_b['in_W']} lp={lp_b['lp_val']} lb={lp_b['farley_lb']}", flush=True)

    # 4. Peres-33(i) complex KS set check (33 rays, 72 orth edges, 16 ONBs)
    rays_i = [Ai[x][a] for x in range(7) for a in range(3)]
    for y in range(6):
        for b in (1, 2):
            rays_i.append(Bi[y][b].conj())
    R = np.array(rays_i)
    O = np.abs(R @ R.conj().T) < 1e-9
    bs_i = [(i, j, k) for i in range(33) for j in range(i+1, 33) if O[i, j]
            for k in range(j+1, 33) if O[i, k] and O[j, k]]
    cls = [[- (i+1), -(j+1)] for i in range(33) for j in range(i+1, 33) if O[i, j]]
    cls += [[i+1, j+1, k+1] for i, j, k in bs_i]
    with Solver(name="cadical195", bootstrap_with=cls) as slv:
        ks_unsat = not slv.solve()

    out = {
        "round": 8,
        "wave": 2,
        "track": "peres_deform_jac",
        "source_peres_cert_sha256": peres_sha,
        "p7_imag_cert_sha256": hashlib.sha256(cert_i_path.read_bytes()).hexdigest(),
        "p7_imag_summary": {
            "fwd_uncovered": chk_fwd["uncovered"],
            "rev_uncovered": chk_rev["uncovered"],
            "drop1_bob_uncovered": drop1_bob,
            "max_zero_amp": float(f"{chk_fwd['max_zero_amp']:.3e}"),
            "alice_comp_err": float(f"{chk_fwd['alice_comp_err']:.3e}"),
            "bob_comp_err": float(f"{chk_fwd['bob_comp_err']:.3e}"),
            "peres33_imag_rays": len(rays_i),
            "peres33_imag_edges": int(O.sum()) // 2,
            "peres33_imag_bases": len(bs_i),
            "peres33_imag_ks_uncolorable": ks_unsat,
        },
        "coplanarity_jacobians": jacs,
        "p7_delta_sweep": p7_sweep,
        "b6_theta_tet_sweep": b6_sweep,
        "total_sec": round(time.time() - t0, 2),
    }
    op = HERE / "results" / "p7_deform_and_jac_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED {op.name} ({out['total_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
