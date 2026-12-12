#!/usr/bin/env python3
"""PC-1816 Round 8 Wave 2 (`round8/peres_deform/`):
Systematic symmetric polyhedral & non-projective tight-frame POVM compression sweep
across ALL classic 3D KS / algebraic ray-basis sets!

Inspired by `Peres-33 7x7 = 49` (replacing 3 bisector ONBs with 1 four-outcome regular
tetrahedron POVM, cutting 7x9 = 63 -> 7x7 = 49), we build explicit symmetric rank-1
tight-frame POVMs in R^3 and C^3:
  1. Regular tetrahedron (4-outcome, w=3/4): standard cube + 5 inscribed dodecahedral orientations!
  2. Regular icosahedron (6-outcome, w=1/2): cyclic (0, 1, +-phi) + 90-deg rotated dual!
  3. Cuboctahedron (6-outcome, w=1/2): cyclic (1, +-1, 0)!
  4. Regular dodecahedron (10-outcome, w=3/10): (1,+-1,+-1) + cyclic (0, 1/phi, +-phi)!
  5. Real 60-deg trine + e_k (4-outcome, w=(1, 2/3, 2/3, 2/3)) + complex Eisenstein trine + e_k!
  6. 5-outcome axis + 4-ray skew-cross ({e_k, (0,1,+-sqrt2), (0,sqrt2,+-1)} & integer CK-31 1:2)!
  7. 6-outcome axis + regular pentagon (w=(1, 2/5, ..., 2/5)) aligned with H3 5-fold axes!
  8. 8-outcome Real 5x11 POVMs (from frozen `followup/real-analogue-game.json`) + O(3,Z) orbit!
  9. 9-outcome Hesse SIC-9 (w=1/3, complex)!
  10. Auto-discovered 4-outcome (`e + 3-ray` planar & 3D tetrahedral `sum w_i |v_i><v_i| = I_3`)
      tight-frame POVMs living strictly inside each library's OWN high-degree rays & cross-lines!

Solves exact HiGHS LP and MILP set covers across m in {4, 5, 6, 7, 8} looking for:
  - ANY overall `< 45` game (complex or real) -> ALARM!
  - ANY all-real `< 49` game (e.g. 6x8=48, 5x9=45, 4x12=48, 8x6=48, 7x6=42) -> REAL_ALARM!

Strictly UNTRUSTED offline sweep — never imported by `verify_peres_deform_r8.py`.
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
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "round8" / "synth_cont"))
sys.path.insert(0, str(ROOT / "round5" / "proj13"))
sys.path.insert(0, str(ROOT / "round8" / "hunt_alg_povm"))
import common_r8 as C  # noqa: E402

PHI = (1.0 + math.sqrt(5.0)) / 2.0
INV_PHI = PHI - 1.0
S2 = math.sqrt(2.0)
S3 = math.sqrt(3.0)
W3 = np.exp(2j * math.pi / 3.0)


def dedup_unit(vecs, tol=1e-8):
    out = []
    for v in vecs:
        a = np.asarray(v, dtype=complex).reshape(3)
        nr = float(np.linalg.norm(a))
        if nr < 1e-11:
            continue
        u = a / nr
        if not any(abs(np.vdot(u, q)) >= 1.0 - tol for q in out):
            out.append(u)
    return out


def bases_from_unit(rays, tol=1e-8):
    M = np.array(rays, dtype=complex)
    O = np.abs(M @ M.conj().T) < tol
    n = len(rays)
    bs = [(i, j, k) for i in range(n) for j in range(i + 1, n) if O[i, j]
          for k in range(j + 1, n) if O[i, k] and O[j, k]]
    return bs, O


def orth_complete(rays, max_rays=280, tol=1e-8):
    out = list(rays)
    n = len(out)
    for i in range(n):
        for j in range(i + 1, n):
            if abs(np.vdot(out[i], out[j])) < tol:
                c = np.cross(out[i].conj(), out[j].conj())
                nr = float(np.linalg.norm(c))
                if nr > 1e-9:
                    u = c / nr
                    if not any(abs(np.vdot(u, q)) >= 1.0 - tol for q in out):
                        out.append(u)
                        if len(out) >= max_rays:
                            return out
    return out


def build_polyhedral_povms():
    """Construct verified symmetric polyhedral tight-frame rank-1 POVMs (steered arrays,
    each entry `(name, is_real, rows)` with exact ||rows^T rows^* - I_3||_F < 1e-12)."""
    frames = []
    def add(name, is_real, vecs, wts):
        rows = np.array([math.sqrt(w) * C.unit_vec(v) for v, w in zip(vecs, wts)], dtype=complex)
        err = float(np.linalg.norm(rows.T @ rows.conj() - np.eye(3), "fro"))
        assert err < 1e-12, f"POVM {name} completeness err {err}"
        frames.append((name, is_real, rows))

    # 1. Standard 4-outcome regular tetrahedron (w = 3/4)
    add("tet_std", True, [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)], [0.75]*4)
    # Also 45-deg rotated tetrahedra around x, y, z axes (hit Peres-33 / sqrt(2) rays!)
    for ax in range(3):
        c, s = math.sqrt(0.5), math.sqrt(0.5)
        R = np.eye(3)
        i1, i2 = [t for t in range(3) if t != ax]
        R[i1,i1]=c; R[i1,i2]=-s; R[i2,i1]=s; R[i2,i2]=c
        vs = [R @ np.array(v, float) for v in [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]]
        add(f"tet_rot45_ax{ax}", True, vs, [0.75]*4)

    # 5 inscribed regular tetrahedra inside the regular dodecahedron (H3 symmetry!)
    dodec_raw = [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]
    for sg in (1, -1):
        dodec_raw.extend([(0, INV_PHI, sg*PHI), (sg*PHI, 0, INV_PHI), (INV_PHI, sg*PHI, 0)])
    dodec_u = dedup_unit(dodec_raw)
    assert len(dodec_u) == 10
    ti = 0
    for comb in itertools.combinations(range(10), 4):
        vs = [dodec_u[i] for i in comb]
        # Regular tetrahedron has all pairwise |<u,v>| == 1/3!
        ips = [abs(np.vdot(vs[a], vs[b])) for a in range(4) for b in range(a+1, 4)]
        if all(abs(x - 1.0/3.0) < 1e-8 for x in ips):
            if ti > 0:  # skip std (already added)
                add(f"tet_h3_{ti}", True, vs, [0.75]*4)
            ti += 1
    assert ti == 5, f"expected 5 inscribed tetrahedra in dodecahedron, got {ti}"

    # 2. 6-outcome regular icosahedron (w = 1/2) + dual 90-deg perm
    ico1 = [(0,1,PHI),(0,1,-PHI),(PHI,0,1),(-PHI,0,1),(1,PHI,0),(1,-PHI,0)]
    ico2 = [(0,PHI,1),(0,-PHI,1),(1,0,PHI),(1,0,-PHI),(PHI,1,0),(-PHI,1,0)]
    add("icosa_6_a", True, ico1, [0.5]*6)
    add("icosa_6_b", True, ico2, [0.5]*6)

    # 3. 6-outcome cuboctahedron (w = 1/2)
    cuboct = [(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]
    add("cuboct_6", True, cuboct, [0.5]*6)

    # 4. 10-outcome regular dodecahedron (w = 3/10) + dual
    add("dodec_10_a", True, dodec_u, [0.3]*10)
    dodec2 = [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]
    for sg in (1,-1):
        dodec2.extend([(0, PHI, sg*INV_PHI), (sg*INV_PHI, 0, PHI), (PHI, sg*INV_PHI, 0)])
    add("dodec_10_b", True, dodec2, [0.3]*10)

    # 5. Real 60-deg trine + e_k (4-outcome, w=(1, 2/3, 2/3, 2/3))
    for ax in range(3):
        e = [0.0,0.0,0.0]; e[ax] = 1.0
        i1, i2 = [t for t in range(3) if t != ax]
        for sh in (0.0, math.pi/6.0):
            vs = [e]
            for k in range(3):
                ang = sh + 2*math.pi*k/3.0
                v = [0.0,0.0,0.0]; v[i1]=math.cos(ang); v[i2]=math.sin(ang)
                vs.append(v)
            add(f"trineR_ax{ax}_s{int(round(sh*6/math.pi))}", True, vs, [1.0, 2/3, 2/3, 2/3])

    # 6. 5-outcome axis + 4-ray skew-cross for ratio r in {sqrt(2), 2, phi}
    for rnm, rv in (("s2", S2), ("2", 2.0), ("phi", PHI)):
        for ax in range(3):
            e = [0.0,0.0,0.0]; e[ax] = 1.0
            i1, i2 = [t for t in range(3) if t != ax]
            vs = [e]
            for a, b in ((1, rv), (1, -rv), (rv, 1), (rv, -1)):
                v = [0.0,0.0,0.0]; v[i1]=a; v[i2]=b; vs.append(v)
            add(f"cross5_{rnm}_ax{ax}", True, vs, [1.0, 0.5, 0.5, 0.5, 0.5])

    # 7. 8-outcome Real 5x11 POVMs + O(3,Z) images
    _, br = C.build_real_5x11()
    r5_8 = [B.real for B in br if B.shape[0] == 8]
    seen_8 = []
    for k, B8 in enumerate(r5_8):
        for perm in itertools.permutations(range(3)):
            P = B8[:, list(perm)]
            # Deduplicate by ray set
            key = frozenset(tuple(round(x, 5) for x in (row/np.linalg.norm(row) * (1 if row[np.argmax(np.abs(row))] > 0 else -1))) for row in P)
            if key not in seen_8:
                seen_8.append(key)
                ws = [float(np.sum(row**2)) for row in P]
                add(f"real5x11_8out_{len(seen_8)-1}", True, [row for row in P], ws)

    # 7b. H3 6-outcome axis + regular pentagon POVMs (w = (1, 2/5, 2/5, 2/5, 2/5, 2/5)) along all 6 icosahedral 5-fold axes!
    for idx_ax, axv in enumerate(ico1):
        e = C.unit_vec(axv).real
        # Build orthonormal pair in e^perp aligned with a 2-fold edge axis
        ref = np.array([1.0, 0.0, 0.0]) if abs(e[0]) < 0.8 else np.array([0.0, 1.0, 0.0])
        u1 = ref - np.dot(ref, e) * e; u1 /= np.linalg.norm(u1)
        u2 = np.cross(e, u1)
        vs = [e] + [math.cos(2*math.pi*k/5.0)*u1 + math.sin(2*math.pi*k/5.0)*u2 for k in range(5)]
        add(f"pent6_ico_{idx_ax}", True, vs, [1.0] + [0.4]*5)

    # 8. Complex Eisenstein trine + e_k (4-outcome) & 6-th root twists (F7/Cabello/E57)
    zeta = np.exp(1j * math.pi / 3.0)
    for ax in range(3):
        e = [0j,0j,0j]; e[ax] = 1.0
        i1, i2 = [t for t in range(3) if t != ax]
        for ph_i, ph in enumerate((1.0, zeta, 1j)):
            vs = [e]
            for k in range(3):
                v = [0j,0j,0j]; v[i1]=1.0; v[i2]=-ph*(W3**k); vs.append(v)
            add(f"trineC_ax{ax}_p{ph_i}", False, vs, [1.0, 2/3, 2/3, 2/3])

    # 9. Complex 9-outcome Hesse SIC-9 (w = 1/3)
    sic9 = []
    for i in range(3):
        for j in range(i+1, 3):
            for k in range(3):
                v = [0j,0j,0j]; v[i]=1.0; v[j]=-(W3**k); sic9.append(v)
    add("hesse_sic9", False, sic9, [1.0/3.0]*9)

    # 10. Complex 5-outcome P7(i) skew-cross
    for ax in range(3):
        e = [0j,0j,0j]; e[ax] = 1.0
        i1, i2 = [t for t in range(3) if t != ax]
        vs = [e]
        for a, b in ((1, 1j*S2), (1, -1j*S2), (1j*S2, 1), (-1j*S2, 1)):
            v = [0j,0j,0j]; v[i1]=a; v[i2]=b; vs.append(v)
        add(f"cross5_is2_ax{ax}", False, vs, [1.0, 0.5, 0.5, 0.5, 0.5])

    # Also include Titov's 12 four-outcome Hesse POVMs inside complex symmetric pool (positive control!)
    _, bt_h = C.build_titov_4x12()
    for hi, Bh in enumerate(bt_h):
        ws = [float(np.sum(np.abs(r)**2).real) for r in Bh]
        add(f"hesse_4out_{hi}", False, [r.conj() for r in Bh], ws)

    return frames


def discover_4out_in_rays(rays, is_real, max_rays_scan=42, max_found=40):
    """Auto-discover genuine 4-outcome tight-frame POVMs (`sum w_i |v_i><v_i| = I_3`, w_i >= 0.05)
    among the top-degree rays of a library (catches Bub/CK-31/H3/Peres tetrahedra & planar trines!)."""
    n = min(len(rays), max_rays_scan)
    R = np.array(rays[:n], dtype=complex)
    # Build real symmetric/Hermitian vectorized projectors (6D real, 9D complex)
    if is_real:
        Rr = R.real
        P = np.column_stack([Rr[:,0]**2, Rr[:,1]**2, Rr[:,2]**2, Rr[:,0]*Rr[:,1], Rr[:,0]*Rr[:,2], Rr[:,1]*Rr[:,2]])
        rhs = np.array([1.0, 1.0, 1.0, 0.0, 0.0, 0.0])
    else:
        P = np.column_stack([
            np.abs(R[:,0])**2, np.abs(R[:,1])**2, np.abs(R[:,2])**2,
            (R[:,0]*R[:,1].conj()).real, (R[:,0]*R[:,2].conj()).real, (R[:,1]*R[:,2].conj()).real,
            (R[:,0]*R[:,1].conj()).imag, (R[:,0]*R[:,2].conj()).imag, (R[:,1]*R[:,2].conj()).imag,
        ])
        rhs = np.array([1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    found = []
    # (a) First scan planar e + 3-ray POVMs (very fast!)
    O = np.abs(R @ R.conj().T) < 1e-8
    for i in range(n):
        nbrs = [j for j in range(n) if O[i, j]]
        if len(nbrs) < 3 or len(nbrs) > 14:
            continue
        for c3 in itertools.combinations(nbrs, 3):
            idx = (i,) + c3
            M = P[list(idx)].T
            ws, *_ = np.linalg.lstsq(M, rhs, rcond=None)
            if np.linalg.norm(M @ ws - rhs) < 1e-8 and np.all(ws >= 0.05):
                # Ensure no orthogonal pair inside c3 (else reducible to ONB!)
                if not (O[c3[0], c3[1]] or O[c3[0], c3[2]] or O[c3[1], c3[2]]):
                    rows = np.array([math.sqrt(ws[k]) * R[idx[k]] for k in range(4)], complex)
                    found.append((f"auto_pl4_{len(found)}", is_real, rows))
                    if len(found) >= max_found // 2:
                        break
        if len(found) >= max_found // 2:
            break
    # (b) Scan genuine 3D tetrahedral 4-tuples with uniform-ish overlaps (0.15 < |<u,v>| < 0.70)
    if n <= 36:
        G = np.abs(R @ R.conj().T)
        for i in range(n):
            cands = [j for j in range(i + 1, n) if 0.15 < G[i, j] < 0.65]
            if len(cands) > 16:
                cands = cands[:16]
            for a_idx in range(len(cands)):
                j = cands[a_idx]
                for b_idx in range(a_idx + 1, len(cands)):
                    k = cands[b_idx]
                    if not (0.15 < G[j, k] < 0.65):
                        continue
                    for c_idx in range(b_idx + 1, len(cands)):
                        l = cands[c_idx]
                        if not (0.15 < G[j, l] < 0.65 and 0.15 < G[k, l] < 0.65):
                            continue
                        M = P[[i, j, k, l]].T
                        ws, *_ = np.linalg.lstsq(M, rhs, rcond=None)
                        if np.linalg.norm(M @ ws - rhs) < 1e-8 and np.all(ws >= 0.05):
                            rows = np.array([math.sqrt(ws[t]) * R[[i,j,k,l][t]] for t in range(4)], complex)
                            found.append((f"auto_tet4_{len(found)}", is_real, rows))
                            if len(found) >= max_found:
                                return found
    return found


def build_ks_libraries():
    libs = {}
    def reg(name, is_real, raw):
        V = dedup_unit(raw)
        bs, O = bases_from_unit(V)
        libs[name] = (is_real, V, bs, O)

    # 1. Peres-33 & Peres-57
    p33 = list(set(itertools.permutations([1,0,0])))
    for sg in (1,-1):
        p33 += list(set(itertools.permutations([1,sg,0])))
        p33 += list(set(itertools.permutations([0,1,sg*S2])))
    for s1 in (1,-1):
        for s2 in (1,-1):
            p33 += list(set(itertools.permutations([1,s1,s2*S2])))
    reg("Peres_33", True, p33)
    Vp57 = orth_complete(libs["Peres_33"][1], max_rays=100)
    bp57, Op57 = bases_from_unit(Vp57)
    libs["Peres_57"] = (True, Vp57, bp57, Op57)

    # 2. CK-31 & completion
    ck31 = [
        (0,0,1),(0,1,-2),(0,1,-1),(0,1,0),(0,1,1),(0,1,2),(0,2,-1),(0,2,1),
        (1,-2,-1),(1,-2,0),(1,-2,1),(1,-1,-2),(1,-1,-1),(1,-1,0),(1,-1,1),(1,-1,2),
        (1,0,-2),(1,0,-1),(1,0,0),(1,0,1),(1,0,2),(1,1,-2),(1,1,-1),(1,1,0),
        (1,1,1),(1,1,2),(2,0,-1),(2,0,1),(2,1,-1),(2,1,0),(2,1,1),
    ]
    reg("CK_31", True, ck31)
    Vckc = orth_complete(libs["CK_31"][1], max_rays=120)
    bckc, Ockc = bases_from_unit(Vckc)
    libs["CK_31_comp"] = (True, Vckc, bckc, Ockc)

    # 3. real2 (49v/26b) & sqrt2_real_ext (109v/38b) & YuOh-13 step1 (25v/16b)
    reg("real2_49v", True, itertools.product([0,1,-1,2,-2], repeat=3))
    reg("sqrt2_real_ext", True, itertools.product([0,1,-1,S2,-S2,2,-2], repeat=3))
    Vyo = orth_complete(dedup_unit(itertools.product([-1,0,1], repeat=3)), max_rays=40)
    byo, Oyo = bases_from_unit(Vyo)
    libs["YuOh_13_s1"] = (True, Vyo, byo, Oyo)

    # 4. H3 icosahedral / Penrose-3D / phi_real
    reg("phi_real", True, itertools.product([0,1,-1,PHI,-PHI,INV_PHI,-INV_PHI], repeat=3))
    h3_ax = [(1,0,0),(0,1,0),(0,0,1)]
    for s1 in (1,-1):
        for s2 in (1,-1):
            h3_ax += [(1, s1*PHI, s2*INV_PHI), (s2*INV_PHI, 1, s1*PHI), (s1*PHI, s2*INV_PHI, 1), (1, s1, s2)]
    for sg in (1,-1):
        h3_ax += [(0,1,sg*PHI),(sg*PHI,0,1),(1,sg*PHI,0),(0,INV_PHI,sg*PHI),(sg*PHI,0,INV_PHI),(INV_PHI,sg*PHI,0)]
    Vh3 = dedup_unit(h3_ax)
    h3_c = list(Vh3) + [np.cross(Vh3[i].real, Vh3[j].real) for i in range(len(Vh3)) for j in range(i+1, len(Vh3))]
    reg("H3_icosa_clos", True, h3_c)
    Vh3o = orth_complete(libs["H3_icosa_clos"][1], max_rays=300)
    bh3o, Oh3o = bases_from_unit(Vh3o)
    libs["H3_icosa_orth"] = (True, Vh3o, bh3o, Oh3o)

    # 5. Bub-1996 / Schuette-33 style mix in Z[sqrt(2)] (containing integer + sqrt(2) rays)
    sch = [
        (0,0,1),(1,0,0),(0,1,0),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),
        (1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),
        (1,1,2),(1,1,-2),(1,-1,2),(1,-1,-2),(1,2,1),(1,2,-1),(1,-2,1),(1,-2,-1),
        (2,1,1),(2,1,-1),(2,-1,1),(2,-1,-1),
        (0,1,S2),(0,1,-S2),(1,0,S2),(1,0,-S2),(S2,1,1),(S2,-1,-1),(1,S2,1),(-1,S2,-1),
    ]
    reg("Schutte_mix_33", True, sch)

    # 6. Complex E57 (57v/22b), Peres_33_imag (33v/16b over Z[i*sqrt(2)]), & Peres_0_union_i!
    u6 = [1.0, -1.0, W3, -W3, W3**2, -(W3**2)]
    reg("E57", False, itertools.product([0.0] + u6, repeat=3))
    p33i = list(set(itertools.permutations([1,0,0])))
    for sg in (1,-1):
        p33i += list(set(itertools.permutations([1,sg,0])))
        p33i += list(set(itertools.permutations([0,1,sg*1j*S2])))
    for s1 in (1,-1):
        for s2 in (1,-1):
            p33i += list(set(itertools.permutations([1,s1,s2*1j*S2])))
    reg("Peres_33_imag", False, p33i)
    reg("Peres_0_union_i", False, p33 + p33i)

    # 7. u12 Fourier + standard (12th roots of unity: {I, diag(1,1,z12^k) F})
    z12 = np.exp(1j * math.pi / 6.0)
    F = np.array([[1,1,1],[1,W3,W3**2],[1,W3**2,W3]], complex) / S3
    u12_r = list(np.eye(3, dtype=complex))
    for k in range(12):
        D = np.diag([1.0, 1.0, z12**k])
        for c in (D @ F).T:
            u12_r.append(c)
    for k in range(6):
        u12_r += [[0,1,z12**k],[0,1,-z12**k],[1,0,z12**k],[1,0,-z12**k],[1,z12**k,0],[1,-z12**k,0]]
    reg("u12_fourier", False, u12_r)
    return libs


def solve_cover_for_alice(alice_rows, bob_pool, target_K, time_limit=1.5):
    """Exact HiGHS LP + MILP word cover of Alice (m settings) by `bob_pool` [(name, rows), ...]."""
    m = len(alice_rows)
    o_a = [A.shape[0] for A in alice_rows]
    # Fast vectorized word indexing
    n_words = 1
    for oa in o_a:
        n_words *= oa
    # Precompute bitmask array over words using broadcasting
    au = [A / np.sqrt(np.sum(np.abs(A)**2, axis=1).real)[:, None] for A in alice_rows]
    # Grid of word indices (n_words, m)
    grids = np.indices(tuple(o_a)).reshape(m, -1)  # (m, n_words)
    cols = []
    col_names = []
    covered_union = np.zeros(n_words, dtype=bool)
    for bname, Brow in bob_pool:
        ob = Brow.shape[0]
        full = (1 << ob) - 1
        bu = Brow / np.sqrt(np.sum(np.abs(Brow)**2, axis=1).real)[:, None]
        w_mask = np.zeros(n_words, dtype=np.int64)
        for x in range(m):
            M = np.abs(au[x].conj() @ bu.T) < 1e-8  # steered convention u^dag r = 0
            rm = np.zeros(o_a[x], dtype=np.int64)
            for a in range(o_a[x]):
                bm = 0
                for b in range(ob):
                    if M[a, b]:
                        bm |= 1 << b
                rm[a] = bm
            w_mask |= rm[grids[x]]
        hit = (w_mask == full)
        if np.any(hit):
            cols.append(hit.astype(np.float64))
            col_names.append(bname)
            covered_union |= hit
    n_unc = int(n_words - int(np.sum(covered_union)))
    if n_unc > 0:
        return {"uncovered": n_unc, "n_words": n_words, "n_active_cols": len(cols),
                "lp": None, "ip": None, "chosen": None}
    A_mat = np.column_stack(cols)
    # Deduplicate identical coverage columns (prefer projective ONB first, then smaller outcome count!)
    nc = A_mat.shape[1]
    c_obj = np.ones(nc)
    lp = linprog(c_obj, A_ub=-A_mat, b_ub=-np.ones(n_words), bounds=(0.0, 1.0), method="highs")
    lp_val = float(lp.fun) if lp.success else None
    ip_val = None
    chosen = None
    if lp_val is not None and math.ceil(lp_val - 1e-7) <= target_K + 2:
        ip = milp(c_obj, integrality=np.ones(nc), bounds=Bounds(0.0, 1.0),
                  constraints=LinearConstraint(A_mat, 1.0, np.inf),
                  options={"time_limit": time_limit})
        if ip.success:
            ip_val = int(round(float(ip.fun)))
            chosen = [col_names[i] for i, v in enumerate(ip.x) if v > 0.5]
    return {"uncovered": 0, "n_words": n_words, "n_active_cols": nc,
            "lp": round(lp_val, 6) if lp_val is not None else None,
            "ip": ip_val, "chosen": chosen}


def _work_lib(args):
    lname, is_real, V, bs, O, poly_frames, seed = args
    t0 = time.time()
    rng = np.random.default_rng(seed)
    # Build Bob pool = ALL library ONBs + matching symmetric polyhedral POVMs + auto-discovered 4-out!
    bob_pool = [(f"onb_{bi}", np.array([V[r] for r in b], complex)) for bi, b in enumerate(bs)]
    n_onb = len(bob_pool)
    for fnm, fr_real, frows in poly_frames:
        if is_real and not fr_real:
            continue
        bob_pool.append((fnm, frows))
    # Sort V by orthogonality degree descending for auto-discovery
    degs = np.sum(O, axis=1)
    top_idx = list(np.argsort(-degs))
    V_top = [V[i] for i in top_idx[:36]]
    auto_4 = discover_4out_in_rays(V_top, is_real, max_rays_scan=min(36, len(V)), max_found=36)
    for fnm, _, frows in auto_4:
        bob_pool.append((fnm, frows))
    n_poly = len(bob_pool) - n_onb

    nb = len(bs)
    shape_res = {}
    alarms = []
    real_alarms = []
    # For m = 4, 5, 6, 7 (and m = 8 for small libraries where 3^8 = 6561 is fast!)
    ms = (4, 5, 6, 7, 8) if nb >= 8 else tuple(range(4, min(nb, 7) + 1))
    for m in ms:
        if nb < m:
            continue
        target_any = 44 // m
        target_real = 48 // m
        # Pick high-incidence tuples: deeper sampling + exact known seeds as positive controls!
        n_samp = 220 if m <= 5 else (260 if m == 6 else (160 if m == 7 else 60))
        cand_tuples = set()
        # Inject exact known record / disjoint seeds when contained in library (positive controls!)
        if lname in ("Peres_33", "Peres_33_imag", "Peres_57", "Peres_0_union_i", "sqrt2_real_ext") and m in (6, 7):
            # Disjoint 7-tuple (or its drop-1 6-tuples)
            for b0 in range(min(nb, 16)):
                sel = [b0]; used = set(bs[b0])
                for b1 in range(nb):
                    if not (set(bs[b1]) & used):
                        sel.append(b1); used.update(bs[b1])
                if len(sel) >= m:
                    cand_tuples.add(tuple(sorted(sel[:m])))
        if lname == "E57" and m in (4, 5, 6, 7):
            # Include exact Titov-4 (MUBs), Cabello-5, and Fourier-7 bases if present!
            std_b = [bi for bi, b in enumerate(bs) if all(sum(abs(c) > 1e-8 for c in V[r]) == 1 for r in b)]
            full_b = [bi for bi, b in enumerate(bs) if all(all(abs(c) > 1e-8 for c in V[r]) for r in b)]
            if std_b and len(full_b) >= m - 1:
                for comb in itertools.islice(itertools.combinations(full_b, m - 1), 160):
                    cand_tuples.add(tuple(sorted((std_b[0],) + comb)))
        if lname in ("real2_49v", "sqrt2_real_ext") and m in (5, 6):
            # Inject exact Real 5x11 Alice-5 bases!
            ar5, _ = C.build_real_5x11()
            a5_idx = []
            for A in ar5:
                for bi, b in enumerate(bs):
                    if all(any(abs(np.vdot(A[a], V[r])) > 1 - 1e-7 for r in b) for a in range(3)):
                        a5_idx.append(bi); break
            if len(a5_idx) == 5:
                if m == 5:
                    cand_tuples.add(tuple(sorted(a5_idx)))
                elif m == 6:
                    for extra_b in range(nb):
                        if extra_b not in a5_idx:
                            cand_tuples.add(tuple(sorted(a5_idx + [extra_b])))
        if lname == "u12_fourier" and m == 7:
            std_b = [bi for bi, b in enumerate(bs) if all(sum(abs(c) > 1e-8 for c in V[r]) == 1 for r in b)]
            full_b = [bi for bi, b in enumerate(bs) if all(all(abs(c) > 1e-8 for c in V[r]) for r in b)]
            if std_b and len(full_b) >= 6:
                for comb in itertools.islice(itertools.combinations(full_b, 6), 120):
                    cand_tuples.add(tuple(sorted((std_b[0],) + comb)))
        # Greedy max-orth-edges & min-shared (disjoint) from varied starts
        for start in range(min(nb, 16)):
            sel = [start]
            while len(sel) < m:
                used = {r for bi in sel for r in bs[bi]}
                rem = [bi for bi in range(nb) if bi not in sel]
                if start % 3 == 0:
                    nxt = max(rem, key=lambda bi: (sum(int(O[r, u]) for r in bs[bi] for u in used), -len(set(bs[bi]) & used)))
                elif start % 3 == 1:
                    nxt = max(rem, key=lambda bi: (-len(set(bs[bi]) & used), sum(int(O[r, u]) for r in bs[bi] for u in used)))
                else:
                    nxt = max(rem, key=lambda bi: (len(set(bs[bi]) & used), sum(int(O[r, u]) for r in bs[bi] for u in used)))
                sel.append(nxt)
            cand_tuples.add(tuple(sorted(sel)))
        # Random high-scoring draws
        pool_draws = []
        for _ in range(min(1800, max(200, n_samp * 5))):
            t = tuple(sorted(int(x) for x in rng.choice(nb, size=m, replace=False)))
            if t in cand_tuples:
                continue
            used = sorted({r for bi in t for r in bs[bi]})
            ne = int(O[np.ix_(used, used)].sum()) // 2
            pool_draws.append((ne, len(used), t))
        pool_draws.sort(reverse=True)
        for _, _, t in pool_draws[:max(0, n_samp - len(cand_tuples))]:
            cand_tuples.add(t)

        # Evaluate projective Alice tuples against `bob_pool` (ONBs + polyhedral POVMs!)
        min_unc = 3 ** m
        n_cov = 0
        best_lp = None
        best_ip = None
        best_tuple = None
        best_chosen = None
        best_used_nonproj = False
        for t in sorted(cand_tuples):
            arows = [np.array([V[r] for r in bs[bi]], complex) for bi in t]
            r = solve_cover_for_alice(arows, bob_pool, target_K=max(target_any, target_real) + 1, time_limit=1.0)
            if r["uncovered"] < min_unc:
                min_unc = r["uncovered"]
            if r["uncovered"] == 0:
                n_cov += 1
                if r["lp"] is not None and (best_lp is None or r["lp"] < best_lp):
                    best_lp = r["lp"]
                if r["ip"] is not None and (best_ip is None or r["ip"] < best_ip):
                    best_ip = r["ip"]
                    best_tuple = list(t)
                    best_chosen = r["chosen"]
                    best_used_nonproj = any(not cn.startswith("onb_") for cn in r["chosen"])
                    prod = m * r["ip"]
                    if prod < 45:
                        alarms.append({"lib": lname, "m": m, "ip": r["ip"], "prod": prod, "tuple": list(t), "chosen": r["chosen"]})
                    elif is_real and prod < 49:
                        real_alarms.append({"lib": lname, "m": m, "ip": r["ip"], "prod": prod, "tuple": list(t), "chosen": r["chosen"]})
        # Also test replacing 1 Alice basis with `tet_std` or `icosa_6_a` or `cuboct_6` (m=5,6,7)
        rev_best_ip = None; rev_best_lp = None; rev_tag = None
        if m in (5, 6, 7):
            extra_a = [("tet_std", poly_frames[0][2])]
            if lname in ("phi_real", "H3_icosa_clos", "H3_icosa_orth"):
                for fnm, _, frows in poly_frames:
                    if fnm == "icosa_6_a":
                        extra_a.append((fnm, frows)); break
            for enm, erows in extra_a:
                if (3 ** (m - 1)) * erows.shape[0] > 4500:
                    continue
                for t in sorted(cand_tuples)[:8]:
                    arows = [np.array([V[r] for r in bs[bi]], complex) for bi in t[:m - 1]] + [erows]
                    r = solve_cover_for_alice(arows, bob_pool, target_K=max(target_any, target_real) + 1, time_limit=0.8)
                    if r["uncovered"] == 0:
                        if r["lp"] is not None and (rev_best_lp is None or r["lp"] < rev_best_lp):
                            rev_best_lp = r["lp"]
                        if r["ip"] is not None and (rev_best_ip is None or r["ip"] < rev_best_ip):
                            rev_best_ip = r["ip"]; rev_tag = f"{enm}+t{list(t[:m-1])}"
                            prod = m * r["ip"]
                            if prod < 45:
                                alarms.append({"lib": lname, "m": m, "ip": r["ip"], "prod": prod, "alice_extra": enm, "tuple": list(t[:m-1]), "chosen": r["chosen"]})
                            elif is_real and prod < 49:
                                real_alarms.append({"lib": lname, "m": m, "ip": r["ip"], "prod": prod, "alice_extra": enm, "tuple": list(t[:m-1]), "chosen": r["chosen"]})
        shape_res[f"m={m}"] = {
            "tested": len(cand_tuples),
            "n_covered": n_cov,
            "min_uncovered": min_unc,
            "best_lp": best_lp,
            "best_ip": best_ip,
            "best_prod": (m * best_ip) if best_ip is not None else None,
            "best_used_nonproj_bob": best_used_nonproj,
            "best_tuple": best_tuple,
            "best_chosen": best_chosen,
            "hybrid_alice_best_lp": rev_best_lp,
            "hybrid_alice_best_ip": rev_best_ip,
            "hybrid_alice_best_tag": rev_tag,
        }
    return {
        "library": lname,
        "is_real": is_real,
        "n_rays": len(V),
        "n_onbs": n_onb,
        "n_poly_and_auto_bob": n_poly,
        "n_auto_4out": len(auto_4),
        "shapes": shape_res,
        "alarms_lt_45": alarms,
        "real_alarms_lt_49": real_alarms,
        "sec": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=3)
    args = ap.parse_args()
    assert 1 <= args.procs <= 6
    (HERE / "results").mkdir(parents=True, exist_ok=True)
    t0 = time.time()

    poly_frames = build_polyhedral_povms()
    libs = build_ks_libraries()
    print(f"=== Polyhedral POVM Compression Sweep: {len(libs)} KS libs x {len(poly_frames)} symmetric tight frames on {args.procs} procs ===", flush=True)
    tasks = [
        (ln, ir, V, bs, O, poly_frames, 8800 + idx)
        for idx, (ln, (ir, V, bs, O)) in enumerate(sorted(libs.items()))
    ]
    with Pool(args.procs) as pool:
        res = list(pool.map(_work_lib, tasks))

    tot_tested = 0; tot_al = 0; tot_ral = 0
    for r in res:
        tot_al += len(r["alarms_lt_45"]); tot_ral += len(r["real_alarms_lt_49"])
        best_str = []
        for mk, sv in sorted(r["shapes"].items()):
            tot_tested += sv["tested"]
            if sv["best_prod"] is not None:
                best_str.append(f"{mk}:{sv['best_ip']}(p={sv['best_prod']}{'*' if sv['best_used_nonproj_bob'] else ''})")
            elif sv["best_lp"] is not None:
                best_str.append(f"{mk}:lp={sv['best_lp']:.1f}")
        print(f"  [LIB {r['library']:16s} {'R' if r['is_real'] else 'C'}] "
              f"{r['n_rays']:3d}v/{r['n_onbs']:2d}b +{r['n_poly_and_auto_bob']:2d}povm "
              f"(auto4={r['n_auto_4out']:2d}) | {' '.join(best_str) or 'no-cover'} "
              f"al={len(r['alarms_lt_45'])} ral={len(r['real_alarms_lt_49'])} ({r['sec']}s)", flush=True)

    poly_meta = [
        {"name": nm, "is_real": ir, "n_outcomes": int(rows.shape[0]),
         "w_min": round(float(np.min(np.sum(np.abs(rows)**2, axis=1).real)), 6),
         "comp_err": float(f"{np.linalg.norm(rows.T @ rows.conj() - np.eye(3), 'fro'):.3e}")}
        for nm, ir, rows in poly_frames
    ]
    out = {
        "round": 8,
        "wave": 2,
        "track": "peres_deform_polyhedral",
        "n_symmetric_frames": len(poly_meta),
        "symmetric_frames": poly_meta,
        "n_libraries": len(res),
        "total_alice_tuples_tested": tot_tested,
        "total_alarms_lt_45": tot_al,
        "total_real_alarms_lt_49": tot_ral,
        "libraries": res,
        "total_sec": round(time.time() - t0, 2),
    }
    op = HERE / "results" / "polyhedral_sweep_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED {op.name}: {tot_tested} tuples, alarms<45={tot_al}, real_alarms<49={tot_ral} ({out['total_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
