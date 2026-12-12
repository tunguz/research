#!/usr/bin/env python3
"""Quick diagnostic:
  1. Exact min(b6) (Peres-33 [2,3,5,6,8,9], m=6, nw=125) — check if 6x8=48 all-real exists!
  2. Exact single-word cuts of `b6 + tet` pinning Re(G) = I_3/3 and testing Im(G) = 0!
  3. Exact O(3,Z)-invariant dual mu for `b6 + tet`!
  4. Exact G_36-invariant dual mu for `mubf6_75_m7`!
"""
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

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
import e57_exact_core as C  # noqa: E402
import povm_core_r8 as PC  # noqa: E402
import cover as COV  # noqa: E402

S2 = math.sqrt(2.0)


def z2f(v):
    a = np.array([c[0] + c[1] * S2 for c in v], dtype=float)
    return a / np.linalg.norm(a)


def main():
    wcert = json.loads((ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json").read_text())
    i3 = np.eye(3, dtype=complex) / 3.0

    # 1. Exact CG & MILP on b6 alone (m=6, nw=125!)
    print("=== [1] b6 alone (Peres-33 [2,3,5,6,8,9], m=6) ===", flush=True)
    b6_vecs = [[z2f(v) for v in s] for s in wcert["bob_z2"][:6]]
    dv6, sr6 = PC.dedup_setting_rays(b6_vecs, tol=1e-9)
    MC6 = PC.build_mc_r8(dv6, sr6, max_exact=5000)
    co6 = PC.make_cone_safe(MC6, G=i3)
    cg6 = PC.run_cg_rigorous(MC6, co6, seed_proj=True, seed_greedy=40, stop_lb=20.0, seconds=20.0, max_iter=80, return_cols=True)
    kv6, ch6 = COV.milp_min_cover(cg6["cols"], MC6.nw, time_limit=15.0)
    print(f"  b6: nr={MC6.nr} nl={MC6.nl} nw={MC6.nw} lp={cg6['lp_restricted']} lb={cg6['best_lb']} "
          f"complete={cg6['complete']} milp={kv6} (prod={6*kv6 if kv6 else None}) iters={cg6['iters']} cols={cg6['n_cols']}", flush=True)
    # Check 3-ray word (e0, e0, e1, e1, e2, e2) etc. — why is Re(G) = I_3/3 pinned?!
    print("  b6 smallest rset sizes:", Counter(bin(m).count("1") for m in MC6.rset_masks))

    # 2. b6 + tet smallest words & exact pinning cuts!
    print("\n=== [2] b6 + tet (m=7, nw=500) pinning analysis ===", flush=True)
    bt_vecs = [[z2f(v) for v in s] for s in wcert["bob_z2"]]
    dv7, sr7 = PC.dedup_setting_rays(bt_vecs, tol=1e-9)
    MC7 = PC.build_mc_r8(dv7, sr7, max_exact=5000)
    print("  b6+tet rset sizes:", Counter(bin(m).count("1") for m in MC7.rset_masks))
    # Find words with rset size == 4 (pick e0 on B0,B1; e1 on B2,B3; e2 on B4,B5; and 1 tet ray!)
    w4 = [wi for wi in range(MC7.nw) if bin(MC7.rset_masks[wi]).count("1") == 4]
    print(f"  words with 4 rays: {len(w4)}")
    for wi in w4:
        rw = MC7.rep_word(wi)
        rs = sorted({sr7[x][rw[x]] for x in range(7)})
        print("   word", rw, "rays:", [np.round(dv7[r].real, 3).tolist() for r in rs])
    # Probe separating cuts at I_3/3 + eps * D for D in diag/offdiag!
    for label, D in [
        ("G00-G11", np.diag([1, -1, 0])),
        ("G01", np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]])),
        ("iG01_skew", np.array([[0, 1j, 0], [-1j, 0, 0], [0, 0, 0]])),
    ]:
        Go = i3 + 0.05 * D
        co = E.FastCone(MC7, G=Go.astype(complex), tol=1e-10, force_complex=True)
        hits = []
        for wi in range(MC7.nw):
            if not co.in_K(MC7.rset_masks[wi]):
                okf, Hf = co.dual_separator(MC7.rset_masks[wi] << MC7.nl)
                if not okf and Hf is not None:
                    trI = float(np.trace(Hf).real / 3.0)
                    trG = float(np.trace(Hf @ Go).real)
                    if abs(trI) < 1e-4:
                        hits.append((bin(MC7.rset_masks[wi]).count("1"), wi, MC7.rep_word(wi), round(trI, 7), round(trG, 6), np.round(Hf / np.max(np.abs(Hf)), 4)))
                if len(hits) >= 3:
                    break
        print(f"  dir {label}: found {len(hits)} tight (Tr~0) cuts:")
        for sz, wi, rw, ti, tg, Hn in hits[:2]:
            print(f"    |r|={sz} w={rw} tr(H*I/3)={ti} tr(H*Go)={tg}\n      H={Hn.tolist()}")

    # Wait: check exact test with G = I/3 + 0.05 * i * [[0,1,0],[-1,0,0],[0,0,0]] in E.check_in_W with force_complex!
    G_sk = i3 + 0.05 * np.array([[0, 1j, 0], [-1j, 0, 0], [0, 0, 0]], complex)
    print("  G_sk eigs:", np.linalg.eigvalsh(G_sk).round(4))
    co_sk = E.FastCone(MC7, G=G_sk, tol=1e-10, force_complex=True)
    viol_sk = [wi for wi in range(MC7.nw) if not co_sk.in_K(MC7.rset_masks[wi])]
    print(f"  G_sk violated words in b6+tet: {len(viol_sk)} / {MC7.nw}", flush=True)
    if viol_sk:
        wi = viol_sk[0]
        _, Hf = co_sk.dual_separator(MC7.rset_masks[wi] << MC7.nl)
        print("    first viol word:", MC7.rep_word(wi), "|r|=", bin(MC7.rset_masks[wi]).count("1"),
              "tr(H*I/3)=", np.trace(Hf).real / 3, "tr(H*G_sk)=", np.trace(Hf @ G_sk).real,
              "max|Im(H)|=", np.max(np.abs(Hf.imag)))

    # 3. Also check b6+tet CG dual mu support!
    co7 = PC.make_cone_safe(MC7, G=i3)
    cg7 = PC.run_cg_rigorous(MC7, co7, seed_proj=True, seed_greedy=30, stop_lb=10.0, seconds=10.0, return_cols=True)
    mu7 = np.asarray(cg7["best_mu_vec"])
    nz7 = np.where(mu7 > 1e-7)[0]
    print(f"\n  b6+tet CG: lp={cg7['lp_restricted']} lb={cg7['best_lb']} |supp(mu)|={len(nz7)} sum(mu)={mu7.sum():.6f}")
    # Print unique rounded mu weights
    print("  mu7 rounded histogram:", Counter(round(float(mu7[i]), 5) for i in nz7))
    print("  max col size on b6+tet:", max(bin(c).count("1") for c in cg7["cols"]))

    # 4. Also check mubf6_75_m7 exact LP with higher node_budget / seconds
    print("\n=== [3] mubf6_75_m7 deeper I_3/3 CG ===", flush=True)
    G57 = C.GlobalE57()
    bt = [0, 10, 11, 12, 14, 16, 19]
    s_vecs = [[np.asarray(G57.rays_c[r], complex) / np.linalg.norm(G57.rays_c[r]) for r in G57.bases[b]] for b in bt]
    dv, sr = PC.dedup_setting_rays(s_vecs, tol=1e-9)
    MC = PC.build_mc_r8(dv, sr, max_exact=5000)
    co = PC.make_cone_safe(MC, G=i3)
    # Build G_36 word orbits and check symmetrized LP dual!
    cg = PC.run_cg_rigorous(MC, co, seed_proj=True, seed_greedy=60, stop_lb=7.49, seconds=35.0, max_iter=150, node_budget=40000, multi_col=8, return_cols=True)
    print(f"  mubf6_75: status={cg['status']} lp={cg['lp_restricted']} lb={cg['best_lb']:.6f} iters={cg['iters']} cols={cg['n_cols']} ({cg['time']}s)", flush=True)
    # Check 1-shot MILP and also check projective + greedy cols
    mu = np.asarray(cg["best_mu_vec"]) if cg.get("best_mu_vec") is not None else None
    if mu is not None:
        print(f"  |supp(mu)|={int(np.sum(mu > 1e-7))} sum={mu.sum():.6f}")


if __name__ == "__main__":
    main()
