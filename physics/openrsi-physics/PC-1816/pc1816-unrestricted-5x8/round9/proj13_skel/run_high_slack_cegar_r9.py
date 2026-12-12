#!/usr/bin/env python3
"""PC-1816 Round 9 (proj13_skel) — Step 4 High-Slack Fixed-Skeleton Ray-Indexed CEGAR Hunt
for 5x8 (product 40) and 6x7 (product 42) projective two-qutrit PT games at |Phi_3>.

Architecture:
  - Reuses ALL 80 frozen exact C^3 cores (65 R4 + 3 R5 + 12 R6 distinct_sos, read-only!)
  - Reuses read-only round4/proj13/certify_core.py (M_lp + regamma_sdp) for in-loop exact blocking
  - Tests:
      1. ALL 5 surviving 5x8 A_0-star skeletons (R=31), PLUS (3,3,2) at Cabello's n=(0,0,0) regime
      2. Extreme Zarankiewicz K_{2,2}-free A-A-disjoint 5x8 skeletons (S_AB=12..17, R=22..27)
         and 6x7 skeletons (S_AB=12..18, R=21..27) — checking Stage 4 (80 cores!) & CEGAR
      3. High-slack d=1, d=2, d=3 shared-basis 5x8 and 6x7 skeletons (R=21..30)
      4. Structured A-A-shared 5x8 and 6x7 skeletons + low-S_AB frontier (5x8 S_AB=3, 6x7 S_AB=0)
  - Concurrency <= 4 workers (OMP_NUM_THREADS=1).
  - Any SAT model surviving 4-basis + 80 frozen cores + in-loop M_lp + regamma_sdp is IMMEDIATELY
    sent to 30-start vectorized complex LM (C^3); any realized game is saved immediately!
  - Also checks if any targeted skeletons close EXACT_UNSAT cleanly!
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import concurrent.futures
import hashlib
import itertools
import json
import sys
import time
from pathlib import Path

import networkx as nx
import numpy as np
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESULTS = HERE / "results"
CERTS = HERE / "certs"
RESULTS.mkdir(parents=True, exist_ok=True)
CERTS.mkdir(parents=True, exist_ok=True)

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "round4" / "proj13"))
import run_control_and_funnel_r9 as CF
import certify_core as CC
import verify_proj13_certs as V4


# ==============================================================================
# 1. Construct maximal Zarankiewicz K_{2,2}-free bipartite skeletons (A-A disjoint)
#    plus structured d=1,2,3 and A-A-shared high-slack skeletons!
# ==============================================================================

def build_k22_free_skeleton(m, n, E_mat):
    """Build exact C4-free ray hypergraph skeleton (R, A_tris, B_tris) from a K_{2,2}-free
    bipartite matrix E_mat in {0, 1}^{m x n} (with A-A disjoint, B-B sharing rays only inside A_x!).
    Wait: remember in A-A disjoint, EVERY Bob basis y with col sum c_y <= 3 chooses 1 ray from each
    A_x with E[x][y] == 1! Two Bob bases y1, y2 sharing 1 Alice basis x (and NO second Alice basis,
    because E is K_{2,2}-free!) can share EITHER the same ray of A_x OR different rays of A_x —
    check C4-freeness directly!"""
    # Check E_mat is K_{2,2}-free!
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            comm = sum(1 for y in range(n) if E_mat[x1][y] == 1 and E_mat[x2][y] == 1)
            if comm >= 2:
                return None
    # Check col sums <= 3!
    if any(sum(E_mat[x][y] for x in range(m)) > 3 for y in range(n)):
        return None
    # Assign rays to A_0..A_{m-1}: 3m disjoint rays!
    A_tris = [(3 * x, 3 * x + 1, 3 * x + 2) for x in range(m)]
    # For each Bob basis y, pick rays from A_x (try spread assignment first, then backtrack for C4-free!)
    # Note: because E is K_{2,2}-free, two Bob bases share at most 1 Alice basis!
    # Wait: if B_y1 picks A_x[a1], A_x2[a2] and B_y2 picks A_x[a1'], A_x3[a3], could that create a C4?
    # Only if a1 == a1' AND B_y1, B_y2 also share a ray outside A (never!), OR a 4-cycle of 4 triangles:
    # A_x - B_y1 - A_x2 - B_y2 - A_x -> NO, because B_y1 and B_y2 only share at most 1 Alice basis!
    # Wait: what about a 3-cycle of Alice-Bob incidences? A_0 - B_0 - A_1 - B_1 - A_2 - B_2 - A_0? That's a 6-cycle, NO C4!
    # What if B_0 picks {A_0[0], A_1[0]}, B_1 picks {A_0[0], A_2[0]}, B_2 picks {A_1[0], A_2[0]}?!
    # CHECK THAT: A_0[0] perp A_1[0] (in B_0), A_0[0] perp A_2[0] (in B_1), A_1[0] perp A_2[0] (in B_2) ->
    # Then {A_0[0], A_1[0], A_2[0]} is a MUTUALLY ORTHOGONAL TRIANGLE, so B_0's 3rd ray MUST equal A_2[0]!!
    # So spreading across DIFFERENT rays of A_x avoids accidental triangles/C4s!
    nxt_r = 3 * m
    B_tris = []
    # Backtracking/greedy with C4-free check!
    adj0 = [set() for _ in range(3 * m + 3 * n)]
    for a, b, c in A_tris:
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    rr = [0] * m
    for y in range(n):
        xs = [x for x in range(m) if E_mat[x][y] == 1]
        # Try combinations of outcomes for xs (at most 3^3 = 27 choices!)
        found_t = None
        doms = [[(rr[x] + k) % 3 for k in range(3)] for x in xs]
        for comb in itertools.product(*doms):
            cand_rays = [3 * xs[i] + comb[i] for i in range(len(xs))]
            # Check pairwise non-adjacent and zero common neighbors in adj0 (dist >= 3 in G0!)
            ok = True
            for i in range(len(cand_rays)):
                for j in range(i + 1, len(cand_rays)):
                    u, v = cand_rays[i], cand_rays[j]
                    if v in adj0[u] or (adj0[u] & adj0[v]):
                        ok = False; break
                if not ok: break
            if ok:
                found_t = cand_rays
                for i, x in enumerate(xs):
                    rr[x] = (comb[i] + 1) % 3
                break
        if found_t is None:
            return None
        while len(found_t) < 3:
            found_t.append(nxt_r); nxt_r += 1
        t = tuple(found_t)
        B_tris.append(t)
        a, b, c = t
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    R = nxt_r
    # Final exact C4-free & E_mat check!
    adj_chk = [set() for _ in range(R)]
    for a, b, c in A_tris + B_tris:
        adj_chk[a].update((b, c)); adj_chk[b].update((a, c)); adj_chk[c].update((a, b))
    for u in range(R):
        for v in range(u + 1, R):
            if len(adj_chk[u] & adj_chk[v]) >= 2:
                return None
    for x in range(m):
        for y in range(n):
            if len(set(A_tris[x]) & set(B_tris[y])) != E_mat[x][y]:
                return None
    return R, A_tris, B_tris


def make_curated_targets(cores, kt):
    """Build curated high-slack target list for BOTH 5x8 and 6x7, checking Stage 4 (80 cores) upfront."""
    targets = []

    def add_target(shape, tag, R, A_tris, B_tris, extra_forbid_edges=(), time_cap=12.0, notes=""):
        m, n = (5, 8) if shape == "5x8" else (6, 7)
        E_mat = [[len(set(A_tris[x]) & set(B_tris[y])) for y in range(n)] for x in range(m)]
        d = sum(1 for x in range(m) for y in range(n) if E_mat[x][y] == 3)
        S_AB = sum(E_mat[x][y] for x in range(m) for y in range(n))
        ub, _ = CF.eval_E_kill_ub(m, n, E_mat, kt)
        targets.append({
            "shape": shape, "tag": tag, "R": R, "d": d, "S_AB": S_AB,
            "kill_ub": ub, "slack": ub - (3 ** m),
            "A_tris": [list(t) for t in A_tris],
            "B_tris": [list(t) for t in B_tris],
            "extra_forbid_edges": [list(e) for e in extra_forbid_edges],
            "time_cap": time_cap, "notes": notes,
        })

    # === 1. 5x8 A_0-star family (ALL 5 surviving partitions + (3,3,2) at Cabello n=(0,0,0)!) ===
    At5 = [(3*x, 3*x+1, 3*x+2) for x in range(5)]
    # Cabello n=(0,0,0) regime on (3,3,2): ZERO cross-orth edges between A_0=(0,1,2) and A_1..A_4=(3..14)!
    forb_n000 = [(a, b) for a in (0, 1, 2) for b in range(3, 15)]
    Bt_332 = [(a, 15 + 2*y, 16 + 2*y) for y, a in enumerate([0, 0, 0, 1, 1, 1, 2, 2])]
    add_target("5x8", "5x8_A0star_3_3_2_n000", 31, At5, Bt_332, extra_forbid_edges=forb_n000,
               time_cap=20.0, notes="UNIQUE surviving 5x8 A0-star at Cabello n=(0,0,0) regime!")
    for c0, c1, c2 in [(3,3,2), (4,2,2), (4,3,1), (4,4,0), (5,2,1)]:
        aa = [0]*c0 + [1]*c1 + [2]*c2
        Bt = [(aa[y], 15 + 2*y, 16 + 2*y) for y in range(8)]
        add_target("5x8", f"5x8_A0star_{c0}_{c1}_{c2}", 31, At5, Bt,
                   time_cap=15.0, notes=f"Surviving 5x8 A0-star ({c0},{c1},{c2}) general n")

    # === 2. 5x8 Extreme Zarankiewicz K_{2,2}-free skeletons (S_AB = 17, 16, 15, 14, 12, 10!) ===
    # Remember: C(5,2) = 10 Alice pairs!
    # S_AB = 17 (MAXIMUM possible K_{2,2}-free on 5x8!): 1 col of weight 3 {0,1,2} + 7 cols covering the remaining 7 pairs!
    rem7_pairs = [(0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4)]
    E_5x8_z17 = [[0]*8 for _ in range(5)]
    for x in (0,1,2): E_5x8_z17[x][0] = 1
    for j, (u, v) in enumerate(rem7_pairs):
        E_5x8_z17[u][j+1] = 1; E_5x8_z17[v][j+1] = 1
    # S_AB = 16: two weight-3 cols {0,1,2}, {0,3,4} (use 6 pairs!) + 4 remaining pairs (1,3),(1,4),(2,3),(2,4) + 2 weight-1 cols!
    E_5x8_z16 = [[0]*8 for _ in range(5)]
    for x in (0,1,2): E_5x8_z16[x][0] = 1
    for x in (0,3,4): E_5x8_z16[x][1] = 1
    for j, (u, v) in enumerate([(1,3),(1,4),(2,3),(2,4)]):
        E_5x8_z16[u][j+2] = 1; E_5x8_z16[v][j+2] = 1
    E_5x8_z16[1][6] = 1; E_5x8_z16[2][7] = 1
    # S_AB = 16 variant B: 8 weight-2 cols (8 of the 10 pairs, e.g. K_5 minus 2 disjoint edges!)
    pairs8 = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4),(3,4)]
    E_5x8_z16b = [[0]*8 for _ in range(5)]
    for j, (u, v) in enumerate(pairs8):
        E_5x8_z16b[u][j] = 1; E_5x8_z16b[v][j] = 1
    # S_AB = 15: 7 weight-2 cols + 1 weight-1 col
    E_5x8_z15 = [[0]*8 for _ in range(5)]
    for j, (u, v) in enumerate(pairs8[:7]):
        E_5x8_z15[u][j] = 1; E_5x8_z15[v][j] = 1
    E_5x8_z15[0][7] = 1
    # S_AB = 14: 6 weight-2 cols + 2 weight-1 cols
    E_5x8_z14 = [[0]*8 for _ in range(5)]
    for j, (u, v) in enumerate(pairs8[:6]):
        E_5x8_z14[u][j] = 1; E_5x8_z14[v][j] = 1
    E_5x8_z14[0][6] = 1; E_5x8_z14[1][7] = 1
    # S_AB = 12: 4 weight-2 cols + 4 weight-1 cols (Cabello+ 4 double-shared!)
    E_5x8_z12 = [[0]*8 for _ in range(5)]
    for j, (u, v) in enumerate([(0,1),(0,2),(0,3),(0,4)]):
        E_5x8_z12[u][j] = 1; E_5x8_z12[v][j] = 1
    for j, u in enumerate([1, 2, 3, 4]):
        E_5x8_z12[u][j+4] = 1
    # S_AB = 10: A0-star + 2 extra shares
    E_5x8_z10 = [[1 if x == 0 else 0 for y in range(8)] for x in range(5)]
    E_5x8_z10[1][0] = 1; E_5x8_z10[2][1] = 1

    for nm, Em in [
        ("5x8_zK22_S17_max", E_5x8_z17),
        ("5x8_zK22_S16_2tri", E_5x8_z16),
        ("5x8_zK22_S16_2reg", E_5x8_z16b),
        ("5x8_zK22_S15", E_5x8_z15),
        ("5x8_zK22_S14", E_5x8_z14),
        ("5x8_zK22_S12", E_5x8_z12),
        ("5x8_zK22_S10", E_5x8_z10),
    ]:
        sk = build_k22_free_skeleton(5, 8, Em)
        if sk is not None:
            R, At, Bt = sk
            add_target("5x8", nm, R, At, Bt, time_cap=15.0, notes=f"Zarankiewicz K22-free 5x8 R={R}")

    # === 3. 5x8 d=1, d=2, d=3 shared-basis + high sharing! ===
    # d=1: B0=A0, remaining 7 Bob bases K_{2,2}-free on A1..A4 (C(4,2)=6 pairs + 1 weight-1 = S_AB = 3+13 = 16, R = 23!)
    At5_d1 = [(3*x, 3*x+1, 3*x+2) for x in range(5)]
    pairs4 = [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
    E_d1_sub = [[0]*7 for _ in range(4)]
    for j, (u, v) in enumerate(pairs4):
        E_d1_sub[u-1][j] = 1; E_d1_sub[v-1][j] = 1
    E_d1_sub[0][6] = 1
    sk_sub = build_k22_free_skeleton(4, 7, E_d1_sub)
    if sk_sub is not None:
        Rs, Ats, Bts = sk_sub
        # Shift vertices by +3 for A0=(0,1,2)=B0!
        At_full = [(0,1,2)] + [tuple(v+3 for v in t) for t in Ats]
        Bt_full = [(0,1,2)] + [tuple(v+3 for v in t) for t in Bts]
        add_target("5x8", "5x8_d1_K22_S16", Rs+3, At_full, Bt_full, time_cap=15.0, notes="d=1 + maximal K22-free on A1..A4")

    # d=1 star: B0=A0, B1..B7 share rays with A1 (star) + A2!
    Bt_d1_star = [(0,1,2)] + [(3 + (y%3), 15+2*y, 16+2*y) for y in range(7)]
    add_target("5x8", "5x8_d1_A1star_S10", 29, At5, Bt_d1_star, time_cap=15.0, notes="d=1 + A1-star on B1..B7")

    # d=2: B0=A0, B1=A1, B2..B7 share rays with A2..A4 (3 weight-2 pairs + 3 weight-1 -> S_AB=15, R=24!)
    Bt_d2_hi = [(0,1,2), (3,4,5), (6,9,15), (7,12,16), (10,13,17), (8,18,19), (11,20,21), (14,22,23)]
    add_target("5x8", "5x8_d2_K22_S15", 24, At5, Bt_d2_hi, time_cap=15.0, notes="d=2 + high K22-free sharing")

    # d=3: B0=A0, B1=A1, B2=A2, B3..B7 share rays with A3, A4 (S_AB=15, R=24!)
    Bt_d3_hi = [(0,1,2), (3,4,5), (6,7,8), (9,12,15), (10,16,17), (11,18,19), (13,20,21), (14,22,23)]
    add_target("5x8", "5x8_d3_K22_S15", 24, At5, Bt_d3_hi, time_cap=15.0, notes="d=3 + high sharing")

    # 5x8 with A-A shared ray (A0, A1 share ray 0) + Cabello-like star on remaining rays!
    At5_aa = [(0,1,2), (0,3,4), (5,6,7), (8,9,10), (11,12,13)]
    Bt5_aa = [(0,14,15), (1,16,17), (2,18,19), (3,20,21), (4,22,23), (5,24,25), (8,26,27), (11,28,29)]
    add_target("5x8", "5x8_AAshared_hub_S9", 30, At5_aa, Bt5_aa, time_cap=12.0, notes="A0-A1 share ray 0 + spread Bob hub")

    # === 4. 6x7 Extreme Zarankiewicz K_{2,2}-free skeletons (S_AB = 18, 17, 16, 14, 12, 7!) ===
    # C(6,2) = 15 Alice pairs!
    # S_AB = 18 (MAXIMUM possible K_{2,2}-free on 6x7!):
    #   4 weight-3 cols (Steiner-like triples on 6 points: {0,1,2},{0,3,4},{1,3,5},{2,4,5} -> 12 pairs!)
    #   + remaining 3 pairs (0,5),(1,4),(2,3) -> 4*3 + 3*2 = 18!! R = 18 + (21 - 18) = 21!!
    E_6x7_z18 = [[0]*7 for _ in range(6)]
    for j, tri in enumerate([(0,1,2),(0,3,4),(1,3,5),(2,4,5)]):
        for x in tri: E_6x7_z18[x][j] = 1
    for j, (u, v) in enumerate([(0,5),(1,4),(2,3)]):
        E_6x7_z18[u][j+4] = 1; E_6x7_z18[v][j+4] = 1
    # S_AB = 17: 3 weight-3 cols + 4 weight-2 cols!
    E_6x7_z17 = [[0]*7 for _ in range(6)]
    for j, tri in enumerate([(0,1,2),(0,3,4),(1,3,5)]):
        for x in tri: E_6x7_z17[x][j] = 1
    for j, (u, v) in enumerate([(2,4),(2,5),(4,5),(0,5)]):
        E_6x7_z17[u][j+3] = 1; E_6x7_z17[v][j+3] = 1
    # S_AB = 16: 2 weight-3 cols + 5 weight-2 cols!
    E_6x7_z16 = [[0]*7 for _ in range(6)]
    for j, tri in enumerate([(0,1,2),(0,3,4)]):
        for x in tri: E_6x7_z16[x][j] = 1
    for j, (u, v) in enumerate([(1,3),(2,4),(1,5),(2,5),(3,5)]):
        E_6x7_z16[u][j+2] = 1; E_6x7_z16[v][j+2] = 1
    # S_AB = 14: 7 weight-2 cols (2-regular on B)!
    E_6x7_z14 = [[0]*7 for _ in range(6)]
    for j, (u, v) in enumerate([(0,1),(0,2),(0,3),(1,4),(2,5),(3,4),(4,5)]):
        E_6x7_z14[u][j] = 1; E_6x7_z14[v][j] = 1
    # S_AB = 12: 5 weight-2 + 2 weight-1
    E_6x7_z12 = [[0]*7 for _ in range(6)]
    for j, (u, v) in enumerate([(0,1),(0,2),(0,3),(1,4),(2,5)]):
        E_6x7_z12[u][j] = 1; E_6x7_z12[v][j] = 1
    E_6x7_z12[3][5] = 1; E_6x7_z12[4][6] = 1
    # S_AB = 7: 6x7 A0-star (3,2,2)!
    At6 = [(3*x, 3*x+1, 3*x+2) for x in range(6)]
    Bt6_322 = [(a, 18+2*y, 19+2*y) for y, a in enumerate([0,0,0,1,1,2,2])]
    add_target("6x7", "6x7_A0star_3_2_2", 32, At6, Bt6_322, time_cap=15.0, notes="6x7 balanced A0-star (3,2,2)")
    # S_AB = 0: 6x7 completely disjoint (frontier test!)
    Bt6_s0 = [(18+3*y, 19+3*y, 20+3*y) for y in range(7)]
    add_target("6x7", "6x7_disjoint_S0", 39, At6, Bt6_s0, time_cap=12.0, notes="6x7 S_AB=0 pure disjoint frontier")

    for nm, Em in [
        ("6x7_zK22_S18_max", E_6x7_z18),
        ("6x7_zK22_S17", E_6x7_z17),
        ("6x7_zK22_S16", E_6x7_z16),
        ("6x7_zK22_S14_2reg", E_6x7_z14),
        ("6x7_zK22_S12", E_6x7_z12),
    ]:
        sk = build_k22_free_skeleton(6, 7, Em)
        if sk is not None:
            R, At, Bt = sk
            add_target("6x7", nm, R, At, Bt, time_cap=15.0, notes=f"Zarankiewicz K22-free 6x7 R={R}")

    # === 5. 6x7 d=1, d=2, d=3 high-slack skeletons! ===
    # d=1 + 6 Bob bases K22-free on A1..A5 (1 weight-3 + 5 weight-2 = 13 -> S_AB=16, R=23!)
    E_6d1 = [[0]*6 for _ in range(5)]
    for x in (0,1,2): E_6d1[x][0] = 1
    for j, (u, v) in enumerate([(0,3),(1,4),(2,3),(2,4),(3,4)]):
        E_6d1[u][j+1] = 1; E_6d1[v][j+1] = 1
    sk6d1 = build_k22_free_skeleton(5, 6, E_6d1)
    if sk6d1 is not None:
        Rs, Ats, Bts = sk6d1
        add_target("6x7", "6x7_d1_K22_S16", Rs+3, [(0,1,2)]+[tuple(v+3 for v in t) for t in Ats],
                   [(0,1,2)]+[tuple(v+3 for v in t) for t in Bts], time_cap=15.0, notes="6x7 d=1 + K22-free")
    # d=2 + 5 Bob bases K22-free on A2..A5 (5 weight-2 pairs -> S_AB=16, R=23!)
    Bt6_d2 = [(0,1,2),(3,4,5),(6,9,18),(7,12,19),(8,15,20),(10,13,21),(11,16,22)]
    add_target("6x7", "6x7_d2_K22_S16", 23, At6, Bt6_d2, time_cap=15.0, notes="6x7 d=2 + K22-free")
    # d=3 + 4 Bob bases on A3..A5 (S_AB=16, R=23!)
    Bt6_d3 = [(0,1,2),(3,4,5),(6,7,8),(9,12,18),(10,15,19),(13,16,20),(11,14,17)]
    # Wait: check (11,14,17) in Bt6_d3: 11 in A3, 14 in A4, 17 in A5 -> C4-free! S_AB = 9+2+2+2+3 = 18, R=21!
    add_target("6x7", "6x7_d3_K22_S18", 21, At6, Bt6_d3, time_cap=15.0, notes="6x7 d=3 + K22-free R=21")

    # === 6. Also add low-S_AB 5x8 S_AB=3 frontier! ===
    # 5x8 S_AB=3: B0 shares (A0[0], A1[0], A2[0]) (159 kills!) + 7 disjoint Bob bases -> R = 15 + 21 = 36!
    Bt5_s3 = [(0, 3, 6)] + [(15+3*y, 16+3*y, 17+3*y) for y in range(7)]
    add_target("5x8", "5x8_frontier_S3_tri", 36, At5, Bt5_s3, time_cap=12.0, notes="5x8 S_AB=3 frontier (1 Bob basis shares 3 Alice rays)")

    return targets


# ==============================================================================
# 2. Worker function: fixed-skeleton ray-indexed SAT + 80-core + M_lp + SDP + LM
# ==============================================================================

_WORKER_CORES = None

def _init_worker():
    global _WORKER_CORES
    _WORKER_CORES = CF.load_80_frozen_cores()


def run_single_skeleton_cegar(tgt):
    t0 = time.time()
    cores = _WORKER_CORES
    tag = tgt["tag"]
    R = tgt["R"]
    A_tris = [tuple(t) for t in tgt["A_tris"]]
    B_tris = [tuple(t) for t in tgt["B_tris"]]
    extra_forb = {tuple(sorted(e)) for e in tgt.get("extra_forbid_edges", [])}
    time_cap = float(tgt["time_cap"])

    # Stage 4 check on skeleton G_0 alone!
    adj0 = [set() for _ in range(R)]
    for a, b, c in A_tris + B_tris:
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    # Verify C4-free on G_0
    for u in range(R):
        for v in range(u + 1, R):
            if len(adj0[u] & adj0[v]) >= 2:
                return {"tag": tag, "shape": tgt["shape"], "R": R, "d": tgt["d"], "S_AB": tgt["S_AB"],
                        "slack": tgt["slack"], "status": "STAGE3_C4_INVALID", "seconds": 0.0}
    v4_0 = CF.find_4basis_violation(R, adj0)
    if v4_0 is not None:
        return {"tag": tag, "shape": tgt["shape"], "R": R, "d": tgt["d"], "S_AB": tgt["S_AB"],
                "slack": tgt["slack"], "status": "EXACT_UNSAT_STAGE4_4BASIS", "seconds": round(time.time()-t0, 3)}
    for co in cores:
        emb = CF.find_core_embedding(co, R, adj0)
        if emb is not None:
            return {"tag": tag, "shape": tgt["shape"], "R": R, "d": tgt["d"], "S_AB": tgt["S_AB"],
                    "slack": tgt["slack"], "status": f"EXACT_UNSAT_STAGE4_CORE",
                    "blocking_core": co["name"], "seconds": round(time.time()-t0, 3)}

    # Build fixed-skeleton ray-indexed CNF!
    nv, cls, ev, _ = CF.build_fixed_skeleton_game_cnf(R, A_tris, B_tris)
    if nv is None:
        return {"tag": tag, "shape": tgt["shape"], "R": R, "d": tgt["d"], "S_AB": tgt["S_AB"],
                "slack": tgt["slack"], "status": "STAGE3_CNF_INVALID", "seconds": round(time.time()-t0, 3)}
    for e in extra_forb:
        if e in ev:
            cls.append([-ev[e]])

    e0_set = {(min(u, v), max(u, v)) for u in range(R) for v in adj0[u] if u < v}

    stats = {
        "tag": tag, "shape": tgt["shape"], "R": R, "d": tgt["d"], "S_AB": tgt["S_AB"],
        "kill_ub": tgt["kill_ub"], "slack": tgt["slack"], "notes": tgt["notes"],
        "n_cross_vars": len(ev), "n_base_clauses": len(cls),
        "models": 0, "blk_4basis": 0, "blk_frozen_core": 0, "blk_mlp": 0, "blk_sdp": 0,
        "lm_tested": 0, "candidates_found": 0, "new_certs": [], "frozen_core_names": [],
        "status": "TIME_LIMIT", "seconds": 0.0,
    }

    with Solver(name="cadical195", bootstrap_with=cls) as slv:
        while time.time() - t0 < time_cap:
            rem_t = time_cap - (time.time() - t0)
            if rem_t <= 0.05:
                break
            slv.conf_budget(200000)
            res = slv.solve_limited()
            if res is False:
                stats["status"] = "EXACT_UNSAT"
                break
            if res is None:
                continue  # check time_cap and keep going if time remains
            stats["models"] += 1
            mset = {v for v in slv.get_model() if v > 0}
            cross_edges = [e for e, vid in ev.items() if vid in mset]
            all_edges = sorted(e0_set | set(cross_edges))
            adj = [set(adj0[u]) for u in range(R)]
            for u, v in cross_edges:
                adj[u].add(v); adj[v].add(u)

            # 1. Check 4-basis 10-ray violation!
            v4 = CF.find_4basis_violation(R, adj)
            if v4 is not None:
                # Core edges of 4-basis
                c4_edges = [(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(5,6),(5,7),(6,7),(5,8),(5,9),(8,9),
                            (1,6),(3,7),(2,8),(4,9)]
                blk = []
                for a, b in c4_edges:
                    e = (min(v4[a], v4[b]), max(v4[a], v4[b]))
                    if e in ev:
                        blk.append(-ev[e])
                assert blk, "4-basis violation had 0 cross edges (should have been caught in Stage 4!)"
                slv.add_clause(sorted(set(blk)))
                stats["blk_4basis"] += 1
                continue

            # 2. Check ALL 80 frozen exact C^3 cores (68 pure-orth + 12 distinct_sos)!
            hit_co = None
            hit_emb = None
            for co in cores:
                emb = CF.find_core_embedding(co, R, adj, max_nodes=15000)
                if emb is not None:
                    hit_co = co; hit_emb = emb; break
            if hit_co is not None:
                blk = []
                for a, b in hit_co["edges"]:
                    e = (min(hit_emb[a], hit_emb[b]), max(hit_emb[a], hit_emb[b]))
                    if e in ev:
                        blk.append(-ev[e])
                assert blk, f"Frozen core {hit_co['name']} had 0 cross edges!"
                slv.add_clause(sorted(set(blk)))
                stats["blk_frozen_core"] += 1
                if hit_co["name"] not in stats["frozen_core_names"]:
                    stats["frozen_core_names"].append(hit_co["name"])
                continue

            # 3. In-loop exact M_lp Farkas certifier!
            vs_n, Rn, el_n, adj_n, tris_n, nte_n = CC.normalize_graph(all_edges)
            cert_lp = CC.try_tier2_M_lp(vs_n, Rn, el_n, adj_n, tris_n, nte_n)
            if cert_lp is not None:
                # Extract support edges actually used by cert_lp and greedily minimize!
                cur_edges = list(all_edges)
                cur_cert = cert_lp
                # Only drop cross-edges (keep minimization fast!)
                for e_drop in list(cross_edges):
                    trial = [e for e in cur_edges if e != e_drop]
                    vs_t, Rt, el_t, adj_t, tris_t, nte_t = CC.normalize_graph(trial)
                    ct = CC.try_tier2_M_lp(vs_t, Rt, el_t, adj_t, tris_t, nte_t)
                    if ct is not None:
                        cur_edges = trial
                        cur_cert = ct
                # Also drop unused E0 edges if possible to get a tiny minimal core!
                e0_in_cur = [e for e in cur_edges if e in e0_set]
                for e_drop in e0_in_cur:
                    trial = [e for e in cur_edges if e != e_drop]
                    vs_t, Rt, el_t, adj_t, tris_t, nte_t = CC.normalize_graph(trial)
                    ct = CC.try_tier2_M_lp(vs_t, Rt, el_t, adj_t, tris_t, nte_t)
                    if ct is not None:
                        cur_edges = trial
                        cur_cert = ct
                # Verify in-memory with V4.verify_cert before trusting!
                V4.verify_cert(cur_cert)
                blk = [-ev[e] for e in cur_edges if e in ev]
                if not blk:
                    stats["blk_mlp"] += 1
                    stats["status"] = "EXACT_UNSAT_E0_MLP"
                    stats["new_certs"].append({"method": "M_lp", "R": int(cur_cert["R"]), "E": len(cur_cert["edges"]), "cert": cur_cert})
                    break
                slv.add_clause(sorted(set(blk)))
                stats["blk_mlp"] += 1
                if len(stats["new_certs"]) < 3 and int(cur_cert["R"]) <= 19:
                    stats["new_certs"].append({"method": "M_lp", "R": int(cur_cert["R"]), "E": len(cur_cert["edges"]), "cert": cur_cert})
                continue

            # 4. In-loop M_sdp / regamma_sdp exact certifier!
            cert_sdp = CC.solve_bounded_dual_sdp(vs_n, Rn, el_n, adj_n, tris_n, nte_n, mode="M_sdp", verbose=False)
            if cert_sdp is None:
                in_tri = sorted({v for t in tris_n for v in t})
                cert_sdp = CC.solve_bounded_dual_sdp(vs_n, Rn, el_n, adj_n, tris_n, nte_n, mode="regamma_sdp",
                                                     u_list=(in_tri if in_tri else list(range(Rn))),
                                                     trace_budget=20.0, eq_bound=20.0, verbose=False)
            if cert_sdp is not None:
                V4.verify_cert(cert_sdp)
                blk = [-ev[e] for e in cross_edges]
                slv.add_clause(sorted(set(blk)))
                stats["blk_sdp"] += 1
                if len(stats["new_certs"]) < 2:
                    stats["new_certs"].append({"method": cert_sdp["method"], "R": int(cert_sdp["R"]), "E": len(cert_sdp["edges"]), "cert": cert_sdp})
                continue

            # 5. SURVIVED ALL EXACT FILTERS!! IMMEDIATELY RUN 30-START VECTORIZED COMPLEX LM!!
            stats["lm_tested"] += 1
            n_succ, best_cost, best_err, best_V = CF.realize_vec_c3(R, all_edges, starts=30, seed0=1000 + stats["models"])
            if n_succ > 0 or best_err < 1e-7:
                # Verify 0 surviving classical words!
                m_a = len(A_tris); n_b = len(B_tris)
                surv = 0
                for w in itertools.product(range(3), repeat=m_a):
                    arays = [A_tris[x][w[x]] for x in range(m_a)]
                    if not any(all(any(b in adj[a] for a in arays) for b in B_tris[y]) for y in range(n_b)):
                        surv += 1; break
                stats["candidates_found"] += 1
                stats["status"] = "CANDIDATE_FOUND"
                cand_p = RESULTS / f"CANDIDATE_{tag}_m{stats['models']}.json"
                cand_p.write_text(json.dumps({
                    "tag": tag, "shape": tgt["shape"], "R": R, "edges": all_edges,
                    "A_tris": tgt["A_tris"], "B_tris": tgt["B_tris"],
                    "lm_succ": n_succ, "best_cost": best_cost, "best_err": best_err,
                    "surviving_words": surv,
                    "V_re": best_V.real.tolist() if best_V is not None else None,
                    "V_im": best_V.imag.tolist() if best_V is not None else None,
                }, indent=2) + "\n", encoding="utf-8")
                break
            else:
                # Record as numerical near-miss / unresolved & block this exact model to continue hunting
                stats.setdefault("lm_unresolved", []).append({
                    "model": stats["models"], "best_cost": best_cost, "best_err": best_err,
                    "n_cross": len(cross_edges),
                })
                slv.add_clause([-ev[e] for e in cross_edges])

    stats["seconds"] = round(time.time() - t0, 3)
    return stats


def main():
    t0 = time.time()
    cores = CF.load_80_frozen_cores()
    kt = CF.exact_unitary_kill_tables()
    targets = make_curated_targets(cores, kt)
    print(f"=== Step 4: Running fixed-skeleton CEGAR on {len(targets)} high-slack 5x8 & 6x7 skeletons (4 workers) ===")
    for t in targets:
        print(f"  queue: {t['tag']:26s} {t['shape']} d={t['d']} S_AB={t['S_AB']:2d} R={t['R']:2d} slack={t['slack']:+5d} ({t['time_cap']:.0f}s)")

    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=4, initializer=_init_worker) as ex:
        futs = [ex.submit(run_single_skeleton_cegar, tgt) for tgt in targets]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            results.append(r)
            print(f"  DONE {r['tag']:26s} | {r['status']:24s} | R={r['R']:2d} S={r['S_AB']:2d} | mod={r.get('models',0):3d} (4b={r.get('blk_4basis',0)},co={r.get('blk_frozen_core',0)},lp={r.get('blk_mlp',0)},sdp={r.get('blk_sdp',0)},lm={r.get('lm_tested',0)}) | {r['seconds']:5.2f}s", flush=True)

    # Sort deterministically by original target order
    order_map = {t["tag"]: i for i, t in enumerate(targets)}
    results.sort(key=lambda r: order_map[r["tag"]])

    # Deduplicate and save any genuinely new exact C^3 cores (non-isomorphic to all 80 frozen cores!)
    # Check isomorphism against all 80 frozen cores + E57 + Peres-33!
    saved_new_certs = []
    existing_graphs = []
    for co in cores:
        G = nx.Graph(); G.add_nodes_from(range(co["R"])); G.add_edges_from(co["edges"])
        existing_graphs.append((co["R"], co["E"], G))
    new_idx = 0
    for r in results:
        for nc in r.pop("new_certs", []):
            cert = nc["cert"]
            Rc = int(cert["R"]); Ec = len(cert["edges"])
            G = nx.Graph(); G.add_nodes_from(range(Rc)); G.add_edges_from(cert["edges"])
            dup = False
            for r0, e0, G0 in existing_graphs:
                if r0 == Rc and e0 == Ec and nx.is_isomorphic(G, G0):
                    dup = True; break
            if not dup:
                new_idx += 1
                fname = f"r9_skel_{nc['method'].lower()}_{new_idx:02d}_{Rc}v_{Ec}e.json"
                cert["label"] = fname[:-5]
                cert["source_skeleton"] = r["tag"]
                p_out = CERTS / fname
                p_out.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
                existing_graphs.append((Rc, Ec, G))
                saved_new_certs.append({"file": f"certs/{fname}", "method": nc["method"], "R": Rc, "E": Ec, "source": r["tag"]})

    tot_models = sum(r.get("models", 0) for r in results)
    tot_4b = sum(r.get("blk_4basis", 0) for r in results)
    tot_co = sum(r.get("blk_frozen_core", 0) for r in results)
    tot_lp = sum(r.get("blk_mlp", 0) for r in results)
    tot_sdp = sum(r.get("blk_sdp", 0) for r in results)
    tot_lm = sum(r.get("lm_tested", 0) for r in results)
    tot_cand = sum(r.get("candidates_found", 0) for r in results)
    n_unsat = sum(1 for r in results if r["status"].startswith("EXACT_UNSAT"))

    summary = {
        "schema": "pc1816_r9_high_slack_hunt_v1",
        "total_skeletons": len(results),
        "exact_unsat_skeletons": n_unsat,
        "total_models": tot_models,
        "exact_blocks": {
            "4basis": tot_4b, "frozen_80_cores": tot_co, "in_loop_mlp": tot_lp, "in_loop_sdp": tot_sdp,
        },
        "lm_tested": tot_lm,
        "candidates_found": tot_cand,
        "new_certs_saved": saved_new_certs,
        "wall_seconds": round(time.time() - t0, 3),
        "runs": results,
    }
    p_out = RESULTS / "high_slack_hunt_r9.json"
    p_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== Step 4 DONE in {summary['wall_seconds']:.2f}s: {len(results)} skeletons, {n_unsat} EXACT_UNSAT, {tot_models} models (4b={tot_4b}, co={tot_co}, lp={tot_lp}, sdp={tot_sdp}, lm={tot_lm}), {tot_cand} candidates, {len(saved_new_certs)} new certs ===")


if __name__ == "__main__":
    main()
