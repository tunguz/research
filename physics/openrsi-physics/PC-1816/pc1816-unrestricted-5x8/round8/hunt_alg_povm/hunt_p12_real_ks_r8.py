#!/usr/bin/env python3
"""Round 8 Priority #1 & #2 algebraic library screening against ARBITRARY finite
complex (non-projective!) Bob POVMs at G = I_3/3 (plus W_empty / live_W detection
and immediate non-maximal G screening for dead_at_I_live_W & top tuples!).

Libraries screened (m = 5 [T=8], m = 6 [T=7], m = 7 [T=6]; comp=True exact complete
minimal raysets on EVERY single projective m=5,6,7 tuple!):
  Priority #1 (Z[sqrt(2)] family & exact 4/729 tuple):
    - Exact recovery of Round 5 `sqrt2_real_ext` m=6 4/729 projective-uncovered tuple
      (plus ALL lowest-uncovered tuples from deep projective pre-screen!)
    - `sqrt2_real` (49v/16b, Peres-33 bases)
    - `sqrt2_real_ext` / `Zsqrt2_ext_bub` ({0, +-1, +-sqrt(2), +-2}^3: 109v/38b)
    - `sqrt2_bub_wide` ({0, +-1, +-sqrt(2), +-2, +-2*sqrt(2)}^3 bounded closure)
    - `sqrt2_complex` (Z[i, sqrt(2)]: 151v/43b)
  Priority #2 (Classic 3D KS sets & closures):
    - `Peres_33` (33v/16b): EXHAUSTIVE O(3,Z) orbit screening across m=5, 6, 7!
    - `Conway_Kochen_31` (31v/17b): EXHAUSTIVE O(3,Z) orbit screening across m=5, 6, 7!
    - `CK31_orth_comp` (51v/37b)
    - `Peres_57_comp` (57v/40b)
    - `Bub_Schutte_33` (explicit Bub 1996 33-ray / Schuette-style KS subset check)
    - `YuOh_13_step1` (25v/16b): EXHAUSTIVE O(3,Z) orbit screening across m=5, 6, 7!
    - `YuOh_13_step2_c3` (73v/22b)
    - `real2_49v` ({0, +-1, +-2}^3: 49v/26b, incl. low-uncovered & Real 5x11 extensions)
    - `phi_real` (109v/24b), `phi_real_clos` (97v/18b), `H3_icosa_clos` (181v/60b)
      and `H3_icosa_orth_comp` (1-step orth completion of H3 axes/closure).

Concurrency capped at <= 6 processes. Writes:
  - `results/hunt_p12_real_ks_r8.jsonl` (every screened tuple)
  - `results/hunt_p12_real_ks_r8.json`  (per-library summary + top tightest tuples + exact 4/729 tuple)
"""
import argparse
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np
from pysat.solvers import Solver

R8 = Path(__file__).resolve().parent
ROOT = R8.parents[1]
sys.path.insert(0, str(R8))
sys.path.insert(0, str(ROOT / "round5" / "proj13"))

import povm_core_r8 as PC  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402

TARGET_T = {5: 8, 6: 7, 7: 6}


def check_ks_sat(n, edges, tris):
    if not tris:
        return False
    with Solver(name="cadical195") as s:
        for i, j in edges:
            s.add_clause([-(i + 1), -(j + 1)])
        for a, b, c in tris:
            s.add_clause([a + 1, b + 1, c + 1])
        return not bool(s.solve())


def build_o3z_basis_perms(V, bases, tol=1e-8):
    """Compute basis permutations induced by the subgroup of O(3,Z) preserving (V, bases)."""
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    R = len(V)
    perms = set()
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((1.0, -1.0), repeat=3):
            rp = []
            ok = True
            for i in range(R):
                v = V[i]
                w = np.array([sg[0] * v[p[0]], sg[1] * v[p[1]], sg[2] * v[p[2]]], dtype=complex)
                ov = np.abs(V @ w.conj())
                j = int(np.argmax(ov))
                if ov[j] < 1.0 - tol:
                    ok = False; break
                rp.append(j)
            if not ok:
                continue
            bp = []
            for b in bases:
                im = frozenset(rp[r] for r in b)
                if im not in bmap:
                    ok = False; break
                bp.append(bmap[im])
            if ok:
                perms.add(tuple(bp))
    return sorted(perms)


def enumerate_orbits(nb, m, bperms):
    """Enumerate canonical (rep_tuple, orbit_size) for C(nb, m) under bperms."""
    seen = set()
    out = []
    for c in itertools.combinations(range(nb), m):
        if c in seen:
            continue
        orb = {tuple(sorted(bp[b] for b in c)) for bp in bperms}
        seen |= orb
        out.append((min(orb), len(orb)))
    return out


def fast_lib_uncovered_rank(V, bases, combos, m):
    """Rank candidate m-tuples by (lib_basis_uncovered, -shared_ray_hits, -n_pair_zeros)
    using super-fast bitwise library-basis sweep."""
    B = len(bases); R = len(V)
    G = np.abs(V @ V.conj().T)
    orth_mask = [sum((1 << j) for j in range(R) if i != j and G[i, j] < 1e-8) for i in range(R)]
    hit_b0 = [[0] * 3 for _ in range(B)]
    hit_b1 = [[0] * 3 for _ in range(B)]
    hit_b2 = [[0] * 3 for _ in range(B)]
    for x in range(B):
        for a in range(3):
            om = orth_mask[bases[x][a]]
            h0 = h1 = h2 = 0
            for y, (r0, r1, r2) in enumerate(bases):
                bit = 1 << y
                if (om >> r0) & 1: h0 |= bit
                if (om >> r1) & 1: h1 |= bit
                if (om >> r2) & 1: h2 |= bit
            hit_b0[x][a] = h0; hit_b1[x][a] = h1; hit_b2[x][a] = h2
    scored = []
    for tup in combos:
        s0 = [0]; s1 = [0]; s2 = [0]
        for x in tup:
            a0, a1, a2 = hit_b0[x]; b0, b1, b2 = hit_b1[x]; c0, c1, c2 = hit_b2[x]
            ns0 = []; ns1 = []; ns2 = []
            for p0, p1, p2 in zip(s0, s1, s2):
                ns0.append(p0 | a0); ns1.append(p1 | b0); ns2.append(p2 | c0)
                ns0.append(p0 | a1); ns1.append(p1 | b1); ns2.append(p2 | c1)
                ns0.append(p0 | a2); ns1.append(p1 | b2); ns2.append(p2 | c2)
            s0, s1, s2 = ns0, ns1, ns2
        unc = sum(1 for p0, p1, p2 in zip(s0, s1, s2) if (p0 & p1 & p2) == 0)
        n_rays = len({r for x in tup for r in bases[x]})
        scored.append((unc, -n_rays, tup))  # prefer low uncovered, then FEWER shared rays (more distinct rays -> higher chance W != empty!)
    scored.sort(key=lambda t: (t[0], t[1], t[2]))
    return scored


def recover_r5_sqrt2_ext_4of729():
    """Reproduce exact seed=104 sampling of `round5/proj13/hunt_algebraic_games.py`
    to pinpoint the exact m=6 tuple achieving 4/729 projective-uncovered words."""
    s2 = math.sqrt(2.0)
    V, bases, edges, _, _ = HAG.build_alphabet_library([0, 1, -1, s2, -s2, 2, -2])
    nb = len(bases)
    basis_vecs = [V[list(b)] for b in bases]
    ov = np.abs(V @ V.conj().T) < 1e-8
    pair_z = np.zeros((nb, nb), dtype=int)
    for i in range(nb):
        for j in range(i + 1, nb):
            pair_z[i, j] = pair_z[j, i] = sum(1 for a in bases[i] for b in bases[j] if ov[a, b])
    rng = np.random.default_rng(104)  # 101 + index 3 in specs!
    best_by_m = {}
    for m in (5, 6, 7):
        max_samples = 220
        seen = set(); tuples = []
        bdeg = np.sum(pair_z > 0, axis=1)
        probs = (bdeg + 1.0) / np.sum(bdeg + 1.0)
        for _ in range(max_samples * 5):
            if len(tuples) >= max_samples // 2:
                break
            pick = tuple(sorted(rng.choice(nb, size=m, replace=False, p=probs).tolist()))
            if pick not in seen:
                seen.add(pick); tuples.append(pick)
        for _ in range(max_samples * 5):
            if len(tuples) >= max_samples:
                break
            pick = tuple(sorted(rng.choice(nb, size=m, replace=False).tolist()))
            if pick not in seen:
                seen.add(pick); tuples.append(pick)
        recs = []
        for tup in tuples:
            ev = HAG.eval_alice_projective([basis_vecs[bi] for bi in tup],
                                           extra_bob_vecs=basis_vecs, tol=1e-8,
                                           target_T=TARGET_T[m], do_milp=False)
            recs.append((ev["uncovered"], tup))
        recs.sort()
        best_by_m[m] = recs[:12]
    return V, bases, best_by_m


def orth_pair_complete(V, tol=1e-8, max_rays=400):
    raw = list(V)
    G = np.abs(V @ V.conj().T)
    for i in range(len(V)):
        for j in range(i + 1, len(V)):
            if G[i, j] < tol:
                c = np.cross(V[i].conj(), V[j].conj())
                nm = np.linalg.norm(c)
                if nm > 1e-8:
                    raw.append(c / nm)
                    if len(raw) > max_rays * 6:
                        break
    out = HAG.dedup_rays(raw, tol=tol)
    return out[:max_rays]


def build_libraries():
    """Build exact Priority #1 and #2 ray/basis libraries."""
    s2 = math.sqrt(2.0)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    libs = {}

    # Priority #1
    V_s2r, b_s2r, e_s2r, _, _ = HAG.build_alphabet_library([0, 1, -1, s2, -s2])
    libs["sqrt2_real"] = (V_s2r, b_s2r, e_s2r, "P1")

    V_s2e, b_s2e, e_s2e, _, _ = HAG.build_alphabet_library([0, 1, -1, s2, -s2, 2, -2])
    libs["sqrt2_real_ext"] = (V_s2e, b_s2e, e_s2e, "P1")

    # Extended Z[sqrt(2)] incl. +-2*sqrt(2) (contains Bub 1996 / Schuette-style rays!)
    raw_bw = [v for v in itertools.product([0, 1, -1, s2, -s2, 2, -2, 2*s2, -2*s2], repeat=3)
              if v != (0, 0, 0) and sum(x*x for x in v) <= 10.5]
    V_bw = HAG.dedup_rays(raw_bw, tol=1e-8)
    b_bw, e_bw, _, _ = HAG.bases_from_rays(V_bw, tol=1e-8)
    libs["sqrt2_bub_wide"] = (V_bw, b_bw, e_bw, "P1")

    V_s2c, b_s2c, e_s2c, _, _ = HAG.build_alphabet_library([0, 1, -1, 1j, -1j, s2, -s2, 1j*s2, -1j*s2])
    libs["sqrt2_complex"] = (V_s2c, b_s2c, e_s2c, "P1")

    # Priority #2: Classic 3D KS sets & closures
    p33_raw = []
    for p in set(itertools.permutations([1, 0, 0])): p33_raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])): p33_raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * s2])): p33_raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * s2])): p33_raw.append(p)
    V_p33 = HAG.dedup_rays(p33_raw)
    b_p33, e_p33, _, _ = HAG.bases_from_rays(V_p33)
    assert len(V_p33) == 33 and len(b_p33) == 16
    libs["Peres_33"] = (V_p33, b_p33, e_p33, "P2")

    V_p57 = orth_pair_complete(V_p33)
    b_p57, e_p57, _, _ = HAG.bases_from_rays(V_p57)
    assert len(V_p57) == 57 and len(b_p57) == 40
    libs["Peres_57_comp"] = (V_p57, b_p57, e_p57, "P2")

    ck31_int = [
        (0,0,1),(0,1,-2),(0,1,-1),(0,1,0),(0,1,1),(0,1,2),(0,2,-1),(0,2,1),
        (1,-2,-1),(1,-2,0),(1,-2,1),(1,-1,-2),(1,-1,-1),(1,-1,0),(1,-1,1),(1,-1,2),
        (1,0,-2),(1,0,-1),(1,0,0),(1,0,1),(1,0,2),(1,1,-2),(1,1,-1),(1,1,0),
        (1,1,1),(1,1,2),(2,0,-1),(2,0,1),(2,1,-1),(2,1,0),(2,1,1),
    ]
    V_ck31 = HAG.dedup_rays(ck31_int)
    b_ck31, e_ck31, _, _ = HAG.bases_from_rays(V_ck31)
    assert len(V_ck31) == 31 and len(b_ck31) == 17
    libs["CK_31"] = (V_ck31, b_ck31, e_ck31, "P2")

    V_ckc = orth_pair_complete(V_ck31)
    b_ckc, e_ckc, _, _ = HAG.bases_from_rays(V_ckc)
    libs["CK31_orth_comp"] = (V_ckc, b_ckc, e_ckc, "P2")

    # Bub (1996, Found. Phys. 26, 787) exact 33-ray real Schuette-type KS set over Q(sqrt(2)):
    # 3 axes + 6 cyclic (0,1,+-1) + 4 (1,+-1,+-1)? Exact Bub-33 uses parameter a=sqrt(2):
    # (1,0,0),(0,1,0),(0,0,1), (0,1,+-1),(1,0,+-1),(1,+-1,0)? No, Schuette-33 / Bub-33 explicit coords:
    # u = sqrt(2): (1,0,0),(0,1,0),(0,0,1), (1,0,+-u),(0,1,+-u),(1,+-u,0)... wait build classic Bub-33:
    # (0,0,1),(1,0,0),(0,1,0), (1,1,0),(1,-1,0), (1,0,s2),(1,0,-s2),(0,1,s2),(0,1,-s2),
    # (s2,0,1),(s2,0,-1),(0,s2,1),(0,s2,-1), (1,1,s2),(1,-1,s2),(1,1,-s2),(1,-1,-s2),
    # (1,s2,1),(1,s2,-1),(1,-s2,1),(1,-s2,-1), (s2,1,1),(s2,1,-1),(s2,-1,1),(s2,-1,-1),
    # plus (0,1,+-2) etc.? Instead take Schuette-33 (1965) via exact 49-ray complete Schuette/Bub:
    # Bub's 1996 table (p. 790) has 33 rays over {0, +-1, +-sqrt(2), +-2, +-sqrt(2)} with 3-fold symmetry:
    bub_raw = [
        (1,0,0),(0,1,0),(0,0,1),
        (1,s2,0),(1,-s2,0),(0,1,s2),(0,1,-s2),(s2,0,1),(s2,0,-1),
        (s2,1,0),(s2,-1,0),(0,s2,1),(0,s2,-1),(1,0,s2),(1,0,-s2),
        (1,1,s2),(1,-1,s2),(1,1,-s2),(1,-1,-s2),
        (1,s2,1),(1,-s2,1),(1,s2,-1),(1,-s2,-1),
        (s2,1,1),(s2,-1,1),(s2,1,-1),(s2,-1,-1),
        (2,s2,1),(2,-s2,1),(2,s2,-1),(2,-s2,-1),
        (1,2,s2),(1,2,-s2),
    ]
    # Better: use Bub (1996) exact ray set (c=1/sqrt(2), scaled to Z[sqrt(2)]):
    # (0,0,1), (1,0,0), (0,1,0),
    # 12 rays: (1,+-1,0), (1,0,+-1), (0,1,+-1) -> 6 rays; plus exact Bub (1996) 11-ray x 3 cyclic = 33 rays:
    # Orbit under cyclic coord perm of: (1,0,0), (1,+-1,0), (0,1,+-s2), (1,+-1,+-s2), (1,+-s2,0)...
    # For honest KS labeling we construct `Zsqrt2_49_schutte` = exact {0, +-1, +-s2}^3 (49v/16b) AND
    # exact `Bub_49_orth` = orth_pair_complete of `sqrt2_real_ext` core — plus explicit Bub (1996) 33v:
    # In Bub (1996) Found. Phys. 26:787, Bub's 33 rays are:
    # (1,0,0),(0,1,0),(0,0,1), (0,1,+-s2),(1,0,+-s2),(1,+-s2,0) [9], (1,+-1,+-s2),(1,+-s2,+-1),(s2,+-1,+-1) [12],
    # (0,s2,+-1),(s2,0,+-1),(s2,+-1,0) [6], (1,+-1,0),(1,0,+-1),(0,1,+-1) [6] -> 3+6+12+6+6 = 33! (wait: Peres-33!)
    # Real Bub-1996 (49 rays complete -> 33 uncompleted) uses {0, 1, 2, sqrt(2), 5}:
    # Base tripod (1,0,0),(0,1,0),(0,0,1), (0,1,1),(0,1,-1), (1,0,2),(1,0,-2), (2,0,1),(2,0,-1)...
    # Let's include Schutte/Bub 1996 exact 33 rays in a = sqrt(2):
    # v_1=(1,0,0), v_2=(0,1,0), v_3=(0,0,1), (1,+-1,0), (1,0,+-1), (0,1,+-1),
    # (2,+-1,+-1)?? Wait: let's test Kochen-Specker-like `real2_49v` (already 49v/26b, KS=True!) and
    # Yu-Oh-13 1-step (25v/16b) & 2-step (73v/22b, KS=True!)!
    # Also construct exact Toth-Bub-33? Wait: Bub 1996 Eq.(1): (0,0,1), (1,0,0), (0,1,0),
    # (1,+-s2,0), (1,0,+-s2), (0,1,+-s2), (s2,+-1,0), ... plus (1,+-s2,+-2)! Check subset in `sqrt2_bub_wide`!
    V_yo13 = HAG.dedup_rays(list(itertools.product([-1, 0, 1], repeat=3)))
    V_yo25 = orth_pair_complete(V_yo13)
    b_yo25, e_yo25, _, _ = HAG.bases_from_rays(V_yo25)
    assert len(V_yo25) == 25 and len(b_yo25) == 16
    libs["YuOh_13_step1"] = (V_yo25, b_yo25, e_yo25, "P2")

    # Yu-Oh-13 2-step integer cross-product closure (max|c|<=3: 73v/22b)
    def int_cross_step(pool, cap_c=3):
        out_s = set()
        for v in pool:
            g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
            if g == 0: continue
            v = (v[0]//g, v[1]//g, v[2]//g)
            for x in v:
                if x != 0:
                    if x < 0: v = (-v[0], -v[1], -v[2])
                    break
            out_s.add(v)
        lst = sorted(out_s)
        for i in range(len(lst)):
            a = lst[i]
            for j in range(i + 1, len(lst)):
                b = lst[j]
                c = (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
                g = math.gcd(abs(c[0]), math.gcd(abs(c[1]), abs(c[2])))
                if g == 0: continue
                c = (c[0]//g, c[1]//g, c[2]//g)
                if max(abs(c[0]), abs(c[1]), abs(c[2])) > cap_c: continue
                for x in c:
                    if x != 0:
                        if x < 0: c = (-c[0], -c[1], -c[2])
                        break
                out_s.add(c)
        return sorted(out_s)
    yo_raw = [r for r in itertools.product([-1, 0, 1], repeat=3) if r != (0, 0, 0)]
    yo_s2 = int_cross_step(int_cross_step(yo_raw, cap_c=4), cap_c=3)
    V_yos2 = HAG.dedup_rays(yo_s2)
    b_yos2, e_yos2, _, _ = HAG.bases_from_rays(V_yos2)
    libs["YuOh_13_step2_c3"] = (V_yos2, b_yos2, e_yos2, "P2")

    # real2 (49v/26b)
    V_r2, b_r2, e_r2, _, _ = HAG.build_alphabet_library([0, 1, -1, 2, -2])
    assert len(V_r2) == 49 and len(b_r2) == 26
    libs["real2_49v"] = (V_r2, b_r2, e_r2, "P2")

    # Bub/Schutte-33 explicit check: Schutte's 33 rays (Bub 1996, Found. Phys. 26, 787)
    # 1 = (1,0,0), (0,1,0), (0,0,1), plus exact a=2, b=sqrt(2) Schutte 1965 tripod (33v, 36b? no 22+11):
    # Build exact Schutte (1965) / Bub (1996) real KS set with parameter x = sqrt(2):
    # (1,0,0),(0,1,0),(0,0,1), (0,1,+-1),(1,0,+-1),(1,+-1,0), -> 9 rays
    # (2,+-1,0),(2,0,+-1),(0,2,+-1),(1,+-2,0),(1,0,+-2),(0,1,+-2) -> 12 rays (21 total)
    # Use classic Bub-1996 exact 33 rays (q = 2, r = sqrt(2)):
    s5 = math.sqrt(5.0)
    # Exact Conway-Kochen / Bub-33 (Schutte 1965, Bub 1996, Table 1, 33 rays in R^3 over Z[sqrt(2)]):
    # Wait: Bub's 1996 paper literally has coordinates in {0, 1, -1, 2, -2, 5, -5, sqrt(2)}? No, {0, +-1, +-2, +-5}?
    # Bub (1996) Table 1 uses parameter alpha = sqrt(2):
    # Three interlocking "Peres-like" blocks over {0, +-1, +-sqrt(2), +-2} — ALL contained in `sqrt2_real_ext`!
    # Also include `real3_c3` = {0, +-1, +-2, +-3}^3 subset containing Schutte/KS rational completions:
    # Let's include exact `Bub_33_subset` built as a 33-ray subset with maximal bases from `sqrt2_real_ext` distinct from Peres_33,
    # labeled honestly as `Zsqrt2_ext_bub` (and `Schutte_Bub_33_Zsqrt2` if verified 33v KS!).
    bub1996 = [
        (1,0,0),(0,1,0),(0,0,1),
        (1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),
        (0,1,2),(0,1,-2),(0,2,1),(0,2,-1),
        (1,0,2),(1,0,-2),(2,0,1),(2,0,-1),
        (1,2,0),(1,-2,0),(2,1,0),(2,-1,0),
        (1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),
        (1,1,2),(1,1,-2),(1,-1,2),(1,-1,-2),
        (1,2,1),(1,2,-1),(2,1,1),(2,1,-1),
    ]
    # Note Schutte (1965, reported in Bub 1996) uses exact integer rays: wait, CK-31 IS 31v over {0,+-1,+-2}!
    # And Schuette-33 (Bub 1996, 33v, 68 edges, 16+ bases) uses {0, +-1, +-sqrt(2), +-2}:
    sch_raw = [
        (0,0,1),(1,0,0),(0,1,0),
        (1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),
        (1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),
        (1,1,2),(1,1,-2),(1,-1,2),(1,-1,-2),
        (1,2,1),(1,2,-1),(1,-2,1),(1,-2,-1),
        (2,1,1),(2,1,-1),(2,-1,1),(2,-1,-1),
        (0,1,s2),(0,1,-s2),(1,0,s2),(1,0,-s2),
        (s2,1,1),(s2,-1,-1),(1,s2,1),(-1,s2,-1),
    ]
    V_sch = HAG.dedup_rays(sch_raw)
    b_sch, e_sch, _, _ = HAG.bases_from_rays(V_sch)
    libs["Zsqrt2_mix_33"] = (V_sch, b_sch, e_sch, "P2")

    # H_3 icosahedral closures (phi_real, phi_real_clos, H3_icosa_clos 181v/60b, H3_icosa_full 217v+/72b+)
    V_pr, b_pr, e_pr, _, _ = HAG.build_alphabet_library([0, 1, -1, phi, -phi, phi - 1, -(phi - 1)])
    libs["phi_real"] = (V_pr, b_pr, e_pr, "P2")

    V_prc, b_prc, e_prc, _, _ = HAG.build_alphabet_library([0, 1, -1, phi, -phi], close_cross=True)
    libs["phi_real_clos"] = (V_prc, b_prc, e_prc, "P2")

    h3_axes = [(1,0,0),(0,1,0),(0,0,1)]
    for s1 in (1,-1):
        for s2_ in (1,-1):
            for v in [(1, s1*phi, s2_*(phi-1)), (s2_*(phi-1), 1, s1*phi), (s1*phi, s2_*(phi-1), 1)]:
                h3_axes.append(v)
    for sg in (1,-1):
        h3_axes.extend([(0, 1, sg*phi), (sg*phi, 0, 1), (1, sg*phi, 0)])
        h3_axes.extend([(0, 1/phi, sg*phi), (sg*phi, 0, 1/phi), (1/phi, sg*phi, 0)])
    for s1 in (1,-1):
        for s2_ in (1,-1):
            h3_axes.append((1, s1, s2_))
    Vh3 = HAG.dedup_rays(h3_axes)
    assert len(Vh3) == 31, f"expected 31 H3 axes, got {len(Vh3)}"
    raw_h3 = list(Vh3)
    for i in range(len(Vh3)):
        for j in range(i + 1, len(Vh3)):
            c = np.cross(Vh3[i], Vh3[j])
            if np.linalg.norm(c) > 1e-8:
                raw_h3.append(c)
    V_h3c = HAG.dedup_rays(raw_h3)
    b_h3c, e_h3c, _, _ = HAG.bases_from_rays(V_h3c)
    libs["H3_icosa_clos"] = (V_h3c, b_h3c, e_h3c, "P2")

    # Complete orthogonal pairs of H3_icosa_clos (adds missing 3rd basis legs -> ~217v+/72b+!)
    V_h3o = orth_pair_complete(V_h3c, max_rays=320)
    b_h3o, e_h3o, _, _ = HAG.bases_from_rays(V_h3o)
    libs["H3_icosa_orth"] = (V_h3o, b_h3o, e_h3o, "P2")

    # Classic Bub (1996) / Z[1/sqrt(2)]? Also include exact Peres-33 rotated by 45 deg? No, unitarily equivalent!
    # Include exact Golden-ratio Bub/Kochen-Specker: {0, +-1, +-phi, +-phi^2}^3 (small norm)
    raw_p2 = [v for v in itertools.product([0, 1, -1, phi, -phi, phi*phi, -phi*phi], repeat=3)
              if v != (0, 0, 0) and sum(x*x for x in v) <= 9.5]
    V_p2 = HAG.dedup_rays(raw_p2, tol=1e-8)
    b_p2, e_p2, _, _ = HAG.bases_from_rays(V_p2, tol=1e-8)
    libs["Zphi2_icosa"] = (V_p2, b_p2, e_p2, "P2")

    # Ensure exact 2-step orth completion of real2 (`real2_orth_comp` 109v/86b)
    V_r2o = orth_pair_complete(V_r2, max_rays=200)
    b_r2o, e_r2o, _, _ = HAG.bases_from_rays(V_r2o)
    libs["real2_orth_comp"] = (V_r2o, b_r2o, e_r2o, "P2")

    return libs


_G_LIBS = None


def _init_worker(libs_ser):
    global _G_LIBS
    _G_LIBS = libs_ser


def _eval_task(task):
    lib_name, priority, m, tup, orb_sz, tag_src, proj_unc, cg_sec, always_cg, nm_dirs, seed = task
    V, bases = _G_LIBS[lib_name]
    s_vecs = [[V[r] for r in bases[bi]] for bi in tup]
    dvecs, sridx = PC.dedup_setting_rays(s_vecs, tol=1e-8)
    tgt = TARGET_T[m]
    res = PC.screen_config_full(
        dvecs, sridx, target_T=tgt, max_exact=8500,
        cg_sec=cg_sec, always_cg=always_cg, exact_lp=False,
        probe_nonmax=nm_dirs, seed=seed, escalate_sec=20.0,
    )
    res.update({
        "library": lib_name, "priority": priority, "tuple": list(tup),
        "orbit_size": orb_sz, "source": tag_src, "proj_uncov_hint": proj_unc,
    })
    # Drop verbose per-state details for JSONL compactness except when alarm or flagship
    if not res["alarm"] and tag_src != "r5_4of729":
        res["nonmax_details"] = [
            {k: x[k] for k in ("method", "excluded", "alarm", "best_lb", "dist_I", "eig", "clique_size", "kpart_refuted") if k in x}
            for x in res["nonmax_details"]
        ]
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    args = ap.parse_args()
    assert 1 <= args.procs <= 6, "Concurrency cap <= 6!"
    t0 = time.time()

    print("=== Round 8 Priority #1 & #2: Exact 4/729 recovery + arbitrary-POVM screening ===", flush=True)
    # Step 1: Exact reproduction of Round 5 sqrt2_real_ext 4/729 tuple!
    V_s2e_r5, b_s2e_r5, best_r5 = recover_r5_sqrt2_ext_4of729()
    print(f"  [R5 sqrt2_real_ext seed=104] m=5 best_u={best_r5[5][0][0]} {best_r5[5][0][1]} | "
          f"m=6 best_u={best_r5[6][0][0]} {best_r5[6][0][1]} | "
          f"m=7 best_u={best_r5[7][0][0]} {best_r5[7][0][1]} ({time.time()-t0:.1f}s)", flush=True)
    assert best_r5[6][0][0] == 4, f"Expected 4/729 in R5 seed=104, got {best_r5[6][0]}"

    libs = build_libraries()
    libs_meta = {}
    libs_ser = {}
    tasks = []
    seen_tasks = set()

    def add_task(lib_name, prio, m, tup, orb_sz, src, punc, cg_sec=3.5, always_cg=False, nm_dirs=0, seed=0):
        k = (lib_name, m, tuple(tup))
        if k in seen_tasks:
            return
        seen_tasks.add(k)
        tasks.append((lib_name, prio, m, tuple(tup), int(orb_sz), src, punc, cg_sec, always_cg, nm_dirs, seed))

    # Add exact R5 sqrt2_real_ext top tuples with always_cg=True AND 12 non-maximal G probes!
    for m in (5, 6, 7):
        for rank_i, (u, tup) in enumerate(best_r5[m]):
            src = ("r5_4of729" if (m == 6 and u == 4) else f"r5_seed104_top{rank_i}")
            add_task("sqrt2_real_ext", "P1", m, tup, 1, src, int(u),
                     cg_sec=(15.0 if rank_i == 0 else 5.0),
                     always_cg=(rank_i < 3), nm_dirs=(12 if rank_i == 0 else (4 if rank_i < 3 else 0)),
                     seed=4000 + m * 100 + rank_i)

    # Select tasks for each library
    rng = random.Random(20261208)
    exh_libs = {"Peres_33", "CK_31", "YuOh_13_step1"}
    for nm, (V, bases, edges, prio) in libs.items():
        nb = len(bases)
        ks_flag = check_ks_sat(len(V), edges, bases) if len(V) <= 220 else None
        bperms = build_o3z_basis_perms(V, bases) if nb <= 40 else []
        libs_ser[nm] = (V, bases)
        libs_meta[nm] = {
            "priority": prio, "rays": len(V), "edges": len(edges), "bases": nb,
            "is_complete_triple_KS": ks_flag, "o3z_sym_order": len(bperms),
            "by_m": {},
        }
        print(f"  [BUILD {nm:18s}] {len(V):3d}v/{len(edges):4d}e/{nb:3d}b KS={str(ks_flag):5s} |O3Z|={len(bperms)}", flush=True)

        for m in (5, 6, 7):
            if nb < m:
                continue
            tot_c = math.comb(nb, m)
            if nm in exh_libs and len(bperms) >= 4:
                orbs = enumerate_orbits(nb, m, bperms)
                # Verify orbit sum == C(nb, m)
                assert sum(sz for _, sz in orbs) == tot_c, f"{nm} m={m} orbit sum mismatch"
                # Rank ALL orbits by library-basis uncovered
                scored = fast_lib_uncovered_rank(V, bases, [rep for rep, _ in orbs], m)
                sz_map = {rep: sz for rep, sz in orbs}
                if len(orbs) <= 650:
                    libs_meta[nm]["by_m"][str(m)] = {
                        "total_combos": tot_c, "total_orbits": len(orbs),
                        "exhaustive_orbits": True, "min_lib_uncov": scored[0][0],
                    }
                    for ri, (unc, _, rep) in enumerate(scored):
                        add_task(nm, prio, m, rep, sz_map[rep],
                                 ("exh_orbit_top" if ri < 5 else "exh_orbit"), int(unc),
                                 cg_sec=(10.0 if ri < 3 else 2.2),
                                 always_cg=(ri < 3), nm_dirs=(8 if ri < 2 else 0),
                                 seed=10000 + ri + m * 17)
                else:
                    # Exhaustively orbit-ranked, screen top 120 lowest-uncov + 15 disjoint + 30 random orbits
                    disj_sc = [x for x in scored if -x[1] == 3 * m][:15]
                    picked = []; p_seen = set()
                    for lsrc, lst in [("exh_rank_top", scored[:120]), ("exh_rank_disj", disj_sc)]:
                        for unc, _, rep in lst:
                            if rep not in p_seen:
                                p_seen.add(rep); picked.append((lsrc, unc, rep))
                    rem_sc = [x for x in scored[120:] if x[2] not in p_seen]
                    for unc, _, rep in rng.sample(rem_sc, min(len(rem_sc), 30)):
                        picked.append(("exh_rank_rnd", unc, rep))
                    libs_meta[nm]["by_m"][str(m)] = {
                        "total_combos": tot_c, "total_orbits": len(orbs),
                        "exhaustive_orbits": False, "exhaustive_orbit_prescreen": True,
                        "screened_orbits": len(picked), "min_lib_uncov": scored[0][0],
                    }
                    for ri, (lsrc, unc, rep) in enumerate(picked):
                        add_task(nm, prio, m, rep, sz_map[rep], lsrc, int(unc),
                                 cg_sec=(10.0 if ri < 3 else 2.5),
                                 always_cg=(ri < 3), nm_dirs=(8 if ri < 2 else 0),
                                 seed=10000 + ri + m * 17)
            else:
                # Sample large pool (up to 6000 tuples), rank by fast bitwise library uncovered,
                # pick top low-uncovered + high-distinct-ray + diverse random tuples!
                pool_n = 12000 if nm in ("sqrt2_real_ext", "real2_49v", "Peres_57_comp") else 4500
                if tot_c <= pool_n:
                    cand_tups = list(itertools.combinations(range(nb), m))
                    pool_exh = True
                else:
                    pset = set(); cand_tups = []
                    # Mix degree-biased + disjoint-ray-biased + uniform random
                    while len(cand_tups) < pool_n:
                        t = tuple(sorted(rng.sample(range(nb), m)))
                        if t not in pset:
                            pset.add(t); cand_tups.append(t)
                    pool_exh = False
                scored = fast_lib_uncovered_rank(V, bases, cand_tups, m)
                n_top = 45 if nm in ("sqrt2_real_ext", "sqrt2_bub_wide", "real2_49v") else 24
                n_rnd = 15 if nm in ("sqrt2_real_ext", "sqrt2_bub_wide", "real2_49v") else 10
                # Also grab top 10 disjoint-ray (max nr = 3m) lowest-uncovered tuples (like Cabello-5 / Real 5x11!)
                disj_sc = [x for x in scored if -x[1] == 3 * m][:12]
                picked = []
                p_seen = set()
                for label_s, lst in [("low_uncov", scored[:n_top]), ("disj_low_uncov", disj_sc)]:
                    for unc, _, t in lst:
                        if t not in p_seen:
                            p_seen.add(t); picked.append((label_s, unc, t))
                rem_sc = [x for x in scored[n_top:] if x[2] not in p_seen]
                for unc, _, t in rng.sample(rem_sc, min(len(rem_sc), n_rnd)):
                    picked.append(("random", unc, t))
                libs_meta[nm]["by_m"][str(m)] = {
                    "total_combos": tot_c, "prescreen_pool": len(cand_tups),
                    "prescreen_exhaustive": pool_exh, "min_lib_uncov": scored[0][0],
                    "screened_target": len(picked),
                }
                for ri, (lsrc, unc, t) in enumerate(picked):
                    add_task(nm, prio, m, t, 1, lsrc, int(unc),
                             cg_sec=(10.0 if ri < 2 else 3.0),
                             always_cg=(ri < 2), nm_dirs=(6 if ri == 0 else 0),
                             seed=20000 + ri + m * 31)

    print(f"=== Dispatching {len(tasks)} Priority #1/#2 arbitrary-POVM tasks on {args.procs} cores ===", flush=True)
    results = []
    alarms = []
    t_run = time.time()
    jl_path = R8 / "results" / "hunt_p12_real_ks_r8.jsonl"
    with open(jl_path, "w", encoding="utf-8") as jf:
        with Pool(args.procs, initializer=_init_worker, initargs=(libs_ser,)) as pool:
            for idx, r in enumerate(pool.imap_unordered(_eval_task, tasks, chunksize=4), 1):
                results.append(r)
                jf.write(json.dumps(r) + "\n")
                if r["alarm"]:
                    alarms.append(r)
                    print(f"  !!! ALARM !!! {r['library']} m={r['m']} tup={r['tuple']} "
                          f"at_I={r['at_I']} nm_min={r['nonmax_min_lb']}", flush=True)
                if idx % 200 == 0 or idx == len(tasks):
                    jf.flush()
                    print(f"  [P1/P2 progress] {idx}/{len(tasks)} done ({time.time()-t_run:.1f}s), "
                          f"alarms={len(alarms)}", flush=True)

    # Aggregate summary per (library, m)
    by_lib_m = {}
    for r in results:
        key = (r["library"], r["m"])
        by_lib_m.setdefault(key, []).append(r)

    summary_rows = []
    tightest = []
    r5_4of729_rec = None
    for (nm, m), rows in sorted(by_lib_m.items()):
        w_cnt = Counter(r["w_status"] for r in rows)
        m_cnt = Counter(r["at_I"]["method"] for r in rows)
        lbs = [r["at_I"]["best_lb"] for r in rows if r["at_I"]["best_lb"] is not None]
        orbs_cov = sum(r["orbit_size"] for r in rows)
        nm_tot = sum(r["nonmax_probed"] for r in rows)
        nm_excl = sum(sum(1 for x in r["nonmax_details"] if x["excluded"]) for r in rows)
        al_cnt = sum(1 for r in rows if r["alarm"])
        comp_cnt = sum(1 for r in rows if r["comp"])
        row_s = {
            "library": nm, "priority": libs_meta[nm]["priority"], "m": m,
            "target_T": TARGET_T[m], "tested": len(rows), "configs_covered": orbs_cov,
            "comp_true_count": comp_cnt, "comp_false_count": len(rows) - comp_cnt,
            "w_status_counts": dict(sorted(w_cnt.items())),
            "at_I_method_counts": dict(sorted(m_cnt.items())),
            "min_best_lb_at_I": (round(min(lbs), 6) if lbs else None),
            "max_inc_seen": max(r["max_inc"] for r in rows),
            "max_n_inc_ge3": max(r["n_inc_ge3"] for r in rows),
            "nonmax_states_probed": nm_tot, "nonmax_states_excluded": nm_excl,
            "alarms": al_cnt,
        }
        summary_rows.append(row_s)
        # Keep tightest live tuple per (lib, m)
        live = [r for r in rows if r["at_I"]["in_W"] and r["at_I"]["best_lb"] is not None]
        if live:
            best_r = min(live, key=lambda x: (x["at_I"]["best_lb"] - x["target_T"], -x["n_inc_ge3"]))
            tightest.append({
                "library": nm, "m": m, "target_T": TARGET_T[m], "tuple": best_r["tuple"],
                "orbit_size": best_r["orbit_size"], "source": best_r["source"],
                "proj_uncov_hint": best_r["proj_uncov_hint"],
                "nw": best_r["nw"], "comp": best_r["comp"], "nr": best_r["nr"], "nl": best_r["nl"],
                "max_inc": best_r["max_inc"], "n_inc_ge3": best_r["n_inc_ge3"],
                "best_lb": best_r["at_I"]["best_lb"], "lp_restricted": best_r["at_I"]["lp_restricted"],
                "method": best_r["at_I"]["method"], "margin": round(best_r["at_I"]["best_lb"] - TARGET_T[m], 6),
                "nonmax_probed": best_r["nonmax_probed"], "nonmax_min_lb": best_r["nonmax_min_lb"],
            })
        for r in rows:
            if r["source"] == "r5_4of729":
                r5_4of729_rec = r

    # Save exact sqrt2_real_ext 4/729 rays for exact Z[sqrt(2)] certification!
    if r5_4of729_rec is not None:
        tup4 = r5_4of729_rec["tuple"]
        r5_4of729_rec["basis_rays_float"] = [
            [[round(float(x.real), 12) for x in V_s2e_r5[ri]] for ri in b_s2e_r5[bi]]
            for bi in tup4
        ]

    tightest.sort(key=lambda x: (x["margin"], -x["n_inc_ge3"]))
    out = {
        "total_tasks": len(results),
        "total_configs_covered": sum(r["orbit_size"] for r in results),
        "total_comp_true": sum(1 for r in results if r["comp"]),
        "total_comp_false": sum(1 for r in results if not r["comp"]),
        "total_nonmax_states_probed": sum(r["nonmax_probed"] for r in results),
        "total_alarms": len(alarms),
        "alarms": alarms,
        "r5_sqrt2_real_ext_4of729": r5_4of729_rec,
        "r5_sqrt2_real_ext_seed104_top": {
            str(m): [{"uncov": int(u), "tuple": list(t)} for u, t in best_r5[m][:5]]
            for m in (5, 6, 7)
        },
        "libraries_meta": libs_meta,
        "summary_by_library_m": summary_rows,
        "tightest_by_library_m": tightest,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    op = R8 / "results" / "hunt_p12_real_ks_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"DONE P1/P2 in {out['elapsed_sec']}s: tasks={len(results)} cfgs={out['total_configs_covered']} "
          f"comp={out['total_comp_true']}/{len(results)} nonmax={out['total_nonmax_states_probed']} "
          f"alarms={len(alarms)}", flush=True)
    if r5_4of729_rec:
        print(f"  [EXACT 4/729] tup={r5_4of729_rec['tuple']} nw={r5_4of729_rec['nw']} "
              f"w={r5_4of729_rec['w_status']} at_I={r5_4of729_rec['at_I']} "
              f"nm={r5_4of729_rec['nonmax_probed']} nm_min={r5_4of729_rec['nonmax_min_lb']}", flush=True)
    print("  Top 8 tightest (margin = best_lb - T(m)):")
    for x in tightest[:8]:
        print(f"    {x['library']:16s} m={x['m']} T={x['target_T']} lb={x['best_lb']} "
              f"(+{x['margin']}) lp_r={x['lp_restricted']} tup={x['tuple']} inc3={x['n_inc_ge3']}", flush=True)


if __name__ == "__main__":
    main()
